import End39
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

def potential40 (l t : ℝ) := (2*π)^2 - l/t^2

structure Eq40 (l : ℝ) (u : ℝ → ℂ) : Prop where
  one : ∀ t, 0 < t → DifferentiableAt ℝ u t
  two : ∀ t, 0 < t → HasDerivAt (deriv u) (potential40 l t • u t) t

namespace Eq40
theorem mk' (e : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (d : ∀ t, 0 < t → HasDerivAt v (potential40 l t • u t) t) : Eq40 l u where
  one t ht := (e t ht).differentiableAt
  two t ht := by
    apply (d t ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (e x hx).deriv

theorem combine (f : Eq40 l u) (g : Eq40 l v) (a b : ℂ) :
    Eq40 l (fun t => a*u t - b*v t) := by
  refine mk' (v:=fun t => a*deriv u t - b*deriv v t) (fun t ht =>
    (((f.one t ht).hasDerivAt.const_mul a).sub ((g.one t ht).hasDerivAt.const_mul b))) ?_
  intro t ht
  convert! ((f.two t ht).const_mul a).sub ((g.two t ht).const_mul b) using 1
  simp only [Complex.real_smul]
  ring

theorem initial (f : Eq40 l u) (ha : 0 < a) (e : u a = 0) (d : deriv u a = 0)
    (ht : 0 < t) : u t = 0 := by
  let A := min a t / 2
  let B := max a t + 1
  have hA : 0 < A := by unfold A;positivity
  have ha' : a ∈ Ioo A B := ⟨by unfold A;linarith [min_le_left a t],
    by unfold B;linarith [le_max_left a t]⟩
  have ht' : t ∈ Icc A B := ⟨by unfold A;linarith [min_le_right a t],
    by unfold B;linarith [le_max_right a t]⟩
  have hp : ContinuousOn (potential40 l) (Icc A B) := by
    intro r hr
    have b : r ≠ 0 := (hA.trans_le hr.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold potential40
    fun_prop (disch:=positivity)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let K : ℝ≥0 := ⟨max 1 C,le_max_of_le_left zero_le_one⟩
  let V := fun r (z : ℂ × ℂ) => (z.2,potential40 l r • z.1)
  have lip (r : ℝ) (hr : r ∈ Ioo A B) : LipschitzOnWith K (V r) univ := by
    apply LipschitzWith.lipschitzOnWith
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [Prod.norm_def]
    apply max_le
    · exact le_trans (norm_snd_le (x-y)) (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    change ‖potential40 l r • x.1 - potential40 l r • y.1‖ ≤ _
    rw [← smul_sub,norm_smul]
    exact mul_le_mul ((hC r (Ioo_subset_Icc_self hr)).trans (le_max_right _ _))
      (norm_fst_le (x-y)) (norm_nonneg _) K.property
  let U := fun r => (u r, deriv u r)
  have j (r : ℝ) (hr : 0 < r) : HasDerivAt U (V r (U r)) r :=
    (f.one r hr).hasDerivAt.prodMk (f.two r hr)
  have c : ContinuousOn U (Icc A B) := fun r hr =>
    (j r (hA.trans_le hr.1)).continuousAt.continuousWithinAt
  have z := ODE_solution_unique_of_mem_Icc (g:=fun _ => (0:ℂ × ℂ)) lip ha' c
    (fun r hr => j r (hA.trans hr.1)) (fun _ _ => mem_univ _) continuousOn_const
    (fun r _ => by simp only [V, Prod.fst_zero, Prod.snd_zero,smul_zero];exact hasDerivAt_const r _)
    (fun _ _ => mem_univ _) (by simp [U,e,d])
  exact congrArg Prod.fst (z ht')
end Eq40

end Spec
end Estimate
end MX19
