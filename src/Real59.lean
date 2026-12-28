import Integral59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

theorem real_box (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ (r : Box H δ) (neg : Bool)
      (p : Pair → Ax) (u : ℕ → ℂ) {L Y : ℝ},
      1 ≤ L → 0 < Y → Y*r.F/r.scale ≤ L →
      (∀ x ∈ r.E, (p x).Small L) → (∀ l ∈ r.S, ‖u l‖ ≤ 1) →
      ‖r.val u (r.transformed neg p Y)‖ ≤ C*L^211*r.price := by
  obtain ⟨C,hc,he⟩ := Sheet59.fixed.sob_bound 211
  have hc' := zero_lt_one.trans_le hc
  have hn : 0 ≤ ∫ w : Plane, snow w := integral_nonneg (fun _ => by unfold snow;positivity)
  refine ⟨5*C*(∫ w : Plane, snow w),by positivity,?_⟩
  filter_upwards [plane_bound hd] with H ha
  intro r neg p u L Y hl hy hf hp hu
  have hl' := zero_lt_one.trans_le hl
  rw [invert]
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 5) :
      ‖r.val u (r.reflect neg p Y t)‖ ≤ (C*L^211*(∫ w : Plane, snow w))*r.price := by
    rw [sample_eq r neg p u Y t hl']
    exact ha r u _ (by positivity) (fun x hx => he _ hl _
      (Sheet59.sample neg (hp x hx) ht r.size.right.1 r.sp hy hf)) hu
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top h).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by norm_num)]
  exact le_of_eq (by ring)

end MX59
