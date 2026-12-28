import Kernel92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open Metric
variable {p a : ℍ → ℝ}

def act (b : Bump) (a : ℍ → ℝ) := onH37 (S b a)
theorem act_eq (b : Bump) (a : ℍ → ℝ) (z : ℍ) :
    act b a z = ∫ w : ℍ, kernel b z w*a w := S_eq _ _ _
theorem act_cont (b : Bump) (i : LocallyIntegrable a volume) : Continuous (act b a) :=
  (S_smooth b i).cont

theorem act_vanish (b : Bump) (p : ℍ → ℝ) {z : ℍ} {R : ℝ} (q : rad b ≤ R)
    (h : z ∉ cthickening R (tsupport p)) : act b p z = 0 := by
  rw [act_eq]
  apply integral_eq_zero_of_ae
  filter_upwards with w
  change kernel b z w*p w=0
  by_cases u : p w = 0
  · rw [u,mul_zero]
  have j : kernel b z w = 0 := by
    by_contra e
    exact h (mem_cthickening_of_dist_le _ w _ _ (subset_tsupport p u)
      (by rw [dist_comm];exact (kernel_ne b e).le.trans q))
  rw [j,zero_mul]

theorem act_compact (b : Bump) (h : HasCompactSupport p) : HasCompactSupport (act b p) := by
  apply (show IsCompact (cthickening (rad b) (tsupport p)) from IsCompact.cthickening h).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ isClosed_cthickening
  exact fun z hz => by_contra fun k => hz (act_vanish _ _ le_rfl k)

theorem joint (b : Bump) :
    Continuous (fun x : ℍ × ℍ => kernel b x.1 x.2) := by
  simp_rw [kernel_eq,u37]
  exact b.continuous.comp (by fun_prop)

theorem act_symm (b : Bump) (i : LocallyIntegrable a volume) (m : Measurable a)
    (c : Continuous p) (h : HasCompactSupport p) :
    (∫ z, p z*act b a z) = ∫ z, act b p z*a z := by
  let K := cthickening (rad b) (tsupport p)
  have k : IsCompact K := IsCompact.cthickening h
  have j := (integrable_indicator_iff k.measurableSet).mpr (i.integrableOn_isCompact k)
  have w : Integrable (Function.uncurry (fun z y : ℍ => p z*(kernel b z y*a y)))
      (volume.prod volume) := by
    apply ((c.integrable_of_hasCompactSupport h).mul_prod j).mono
      ((c.measurable.comp measurable_fst).mul ((joint b).measurable.mul
        (m.comp measurable_snd))).aestronglyMeasurable
    filter_upwards with x
    rcases x with ⟨z,y⟩
    change ‖p z*(kernel b z y*a y)‖ ≤ ‖p z*K.indicator a y‖
    by_cases m : p z = 0
    · simp [m]
    by_cases t : kernel b z y = 0
    · simp [t]; positivity
    have e : y ∈ K := mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport p m) (kernel_ne b t).le
    rw [indicator_of_mem e,norm_mul,norm_mul,norm_mul]
    have l : ‖kernel b z y‖ ≤ 1 := by
      rw [kernel,Real.norm_of_nonneg b.nonneg]
      exact b.le_one
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) l) (norm_nonneg _)
  have v (y : ℍ) : (∫ z : ℍ, p z*(kernel b z y*a y)) = act b p y*a y := by
    rw [act_eq,←integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    rw [kernel_symm b z y];ring
  have t := integral_integral_swap w
  simp_rw [v,integral_const_mul] at t
  simp_rw [act_eq] at t ⊢
  exact t
end MX92
