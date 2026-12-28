import Inverse46
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
variable [Fact q.Prime]
theorem arrowInt46 (W : Window46 w) (χ : Char45 q) (a : ℕ → ℂ) (hn : 0 < N) (b : ℕ) :
    Integrable (arrow46 w a χ N b) ∧
    (∫ t, ‖arrow46 w a χ N b t‖) ≤ (‖a b‖/(b:ℝ)^(2:ℝ)) *
      ((‖norm46‖ * (N:ℝ)^(2:ℝ)) * ∫ t : ℝ, ‖mellin (g46 w) (absc46 2 t)‖) := by
  have i : Integrable (fun t : ℝ => mellin (g46 w) (absc46 2 t)) := by
    have u : Integrable (fun y : ℝ => mellin (g46 w) (((2:ℝ):ℂ)+y*Complex.I)) :=
      vertical46 W 2
    simpa [absc46,sub_eq_add_neg] using u.comp_neg
  have c : Continuous (arrow46 w a χ N b) := by
    have h : Continuous (mellin (g46 w)) :=
      (show Differentiable ℂ (mellin (g46 w)) from fun s => (W.mellin s).2).continuous
    unfold arrow46 Lterm46 mon46 absc46
    fun_prop
  have v := (i.norm.const_mul (‖norm46‖ * (N:ℝ)^(2:ℝ))).const_mul (‖a b‖/(b:ℝ)^(2:ℝ))
  have l (t : ℝ) : ‖arrow46 w a χ N b t‖ ≤ (‖a b‖/(b:ℝ)^(2:ℝ)) *
      (‖norm46‖ * (N:ℝ)^(2:ℝ) * ‖mellin (g46 w) (absc46 2 t)‖) := by
    have h := LtermBound46 χ (s:=absc46 2 t) (by rw [realLine46]; norm_num) a b
    rw [realLine46] at h
    rw [arrow46,norm_mul,norm_mul,norm_mul,monReal46 (by positivity),realLine46]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)) (by positivity)) ?_
    exact le_of_eq (by ring)
  have u := v.mono' c.aestronglyMeasurable (Eventually.of_forall l)
  refine ⟨u,?_⟩
  simpa only [integral_const_mul] using integral_mono u.norm v l

theorem rightFubini46 (W : Window46 w) (χ : Char45 q) (u : absolute44 a) (hn : 0 < N) :
    (∫ t : ℝ, ∑' b, arrow46 w a χ N b t) = input45 a w N χ := by
  have c := fun b => arrowInt46 W χ a hn b
  have s : Summable (fun b => ∫ t, ‖arrow46 w a χ N b t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun b => (c b).2) ((u 2 (by norm_num)).mul_right _)
  rw [← (hasSum_integral_of_summable_integral_norm (fun b => (c b).1) s).tsum_eq]
  simp_rw [arrowValue46 W χ a hn]
  refine tsum_eq_sum (s:=Finset.range (2*N+1)) ?_
  intro b e
  have h : 2*N < b := by simp only [Finset.mem_range] at e;omega
  have l : 2 < (b:ℝ)/N := (lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  simp [g46,W.high _ (by nlinarith : 4 < ((b:ℝ)/N)^2)]

theorem rightEdge46 (W : Window46 w) (χ : Char45 q) (u : absolute44 a) (hn : 0 < N)
    {L : ℂ → ℂ} (ds : ∀ s : ℂ, 1 < s.re → L s = series46 a χ s) :
    input45 a w N χ = ∫ t : ℝ, MX18.row (edge46 w L N 2) 0 t := by
  rw [← rightFubini46 W χ u hn]
  apply integral_congr_ae
  filter_upwards with t
  simp only [MX18.row,Complex.ofReal_zero,zero_mul,add_zero,edge46]
  rw [ds _ (by rw [realLine46]; norm_num),series46]
  simp only [arrow46,tsum_mul_left,tsum_mul_right]

end Spec
end Estimate
end MX19
