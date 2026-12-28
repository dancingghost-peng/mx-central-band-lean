import Final94
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

open Complex
def power (p : ℕ) (z : ℂ) := Complex.exp (2*z*Real.log p)
def loc (p : ℕ) (z : ℂ) := ((p : ℂ)-1)/(power p z - 1)
def diag (n : ℕ) (z : ℂ) :=
  completedRiemannZeta (2*z-1) / completedRiemannZeta (2*z) *
  ∏ p ∈ n.primeFactors, loc p z

theorem extend {F G : ℂ → ℂ} (h : Meromorphic F) (j : Meromorphic G)
    (a : ∀ z : ℂ, 1 < z.re → F z = G z) (x : ℂ) :
    F =ᶠ[𝓝[≠] x] G := by
  have u : MeromorphicOn (F-G) univ := fun z _ => (h z).sub (j z)
  have v : meromorphicOrderAt (F-G) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have k : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (Complex.continuous_re.continuousAt (x:=(2:ℂ))).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [k.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr (a z hz)
  have r : meromorphicOrderAt (F-G) x = ⊤ := by
    by_contra e
    exact u.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ x) (mem_univ 2) e v
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp r] with z hz
  exact sub_eq_zero.mp hz

theorem lambda_comp {g : ℂ → ℂ} (h : Differentiable ℂ g) :
    Meromorphic (fun z => completedRiemannZeta (g z)) := by
  simp_rw [completedRiemannZeta_eq]
  intro z
  have b := (h.analyticAt z).meromorphicAt
  have c : MeromorphicAt (fun _ : ℂ => (1:ℂ)) z := analyticAt_const.meromorphicAt
  exact (((differentiable_completedZeta₀.comp h).analyticAt z).meromorphicAt.sub (c.div b)).sub
    (c.div (c.sub b))

theorem diag_meromorphic (n : ℕ) : Meromorphic (diag n) := by
  intro z
  have j := lambda_comp (g:=fun z => 2*z-1) (by fun_prop) z
  have h := lambda_comp (g:=fun z => 2*z) (by fun_prop) z
  apply (j.div h).mul
  apply MeromorphicAt.fun_prod
  intro p _
  exact analyticAt_const.meromorphicAt.div
    ((show Differentiable ℂ (fun z => power p z - 1) by unfold power;fun_prop).analyticAt z).meromorphicAt

theorem diag_cont (n : ℕ) (a : 1/2 < y) (b : y < 1) :
    ContinuousAt (diag n) (y:ℂ) := by
  have u : 1 < (2*(y:ℂ)).re := by simp; linarith
  have i : 2*(y:ℂ) ≠ 0 := fun h => by rw [h] at u;norm_num at u
  have j : 2*(y:ℂ) ≠ 1 := fun h => by rw [h] at u;norm_num at u
  have r : 2*(y:ℂ)-1 ≠ 1 := by
    intro e
    have v := congrArg Complex.re e
    simp at v;linarith
  have v := differentiableAt_completedZeta (sub_ne_zero.mpr j) r
  have w := differentiableAt_completedZeta i j
  have h : completedRiemannZeta (2*(y:ℂ)) ≠ 0 := by
    have z := riemannZeta_ne_zero_of_one_lt_re u
    rw [riemannZeta_def_of_ne_zero i] at z
    intro e; exact z (by rw [e,zero_div])
  refine ContinuousAt.mul ((v.continuousAt.comp (f:=fun z => 2*z-1) (by fun_prop)).div
    (w.continuousAt.comp (f:=fun z => 2*z) (by fun_prop)) h) ?_
  apply tendsto_finsetProd (f:=loc)
  intro p hp
  have l := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  apply ContinuousAt.div continuousAt_const (by unfold power;fun_prop)
  apply sub_ne_zero.mpr
  intro e
  have z := congrArg (fun v : ℂ => ‖v‖) e
  change ‖Complex.exp _‖ = ‖(1:ℂ)‖ at z
  rw [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at z
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at z u
  exact (mul_pos (zero_lt_one.trans u) l).ne' z

theorem no_pole {F : ℂ → ℂ} (h : Meromorphic F)
    (e : ∀ z : ℂ, 1 < z.re → F z = diag n z) (a : 1/2 < y) (b : y < 1) :
    Tendsto (fun z => (z-(y:ℂ))*F z) (𝓝[≠] (y:ℂ)) (𝓝 0) := by
  have c : ContinuousAt (fun z : ℂ => (z-(y:ℂ))*diag n z) (y:ℂ) :=
    (continuousAt_id.sub continuousAt_const).mul (diag_cont n a b)
  have d := c.continuousWithinAt (s:={(y:ℂ)}ᶜ) |>.tendsto
  simp only [sub_self,zero_mul] at d
  apply d.congr'
  filter_upwards [extend h (diag_meromorphic n) e (y:ℂ)] with z hz
  rw [hz]

end MX95
