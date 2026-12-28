import Joint48
import Pay48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open MeasureTheory Filter ArithmeticFunction
open MX18 MX19.Estimate MX19.Estimate.Spec
open scoped ENNReal
theorem plane48 (b : Strip23) (s : ℕ) (F : Sheet) {B : ℝ}
    (ha : ∀ w : Plane, ‖atom23 (s*b.P) b.X b.sgn b.D b.S F b.A b.φ 224 w‖ ≤
      B*(1+‖w‖)^224) :
    ‖triple23 b.D b.S (b.K.image (·*b.P)) F (entry23 (s*b.P) b.X b.sgn b.A b.φ)‖ ≤
      B * (physical b.D F 227 * ∫ w : Plane, snow w) := by
  have ho (c : ℕ) (hc : c ∉ b.K.image (·*b.P)) (hc' : 0 < c) (hd : s*b.P ∣ c) :
      b.φ.f (Real.log c) = 0 := by
    obtain ⟨k,rfl⟩ := (dvd_mul_left b.P s).trans hd
    rw [mul_comm b.P k] at *
    exact b.out _ (fun hk => hc (mem_image_of_mem _ hk)) (Nat.pos_of_mul_pos_right hc')
  rw [separate23 _ _ _ _ _ _ _ _ _ 224 ho,← (param_mass (physical b.D F 227) 224).2,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((param_mass _ _).1.const_mul B)
  filter_upwards with w
  have hn := (physical_ge b.D F 227).1
  have hz : 0 ≤ MX19.allowance (physical b.D F 227) 224 w := by unfold MX19.allowance; positivity
  change ‖(MX19.allowance (physical b.D F 227) 224 w : ℂ)*_‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (ha w) hz
theorem strip48 (b : Strip23) {B C F₀ Q U : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F₀)
    (hU : 0 ≤ U) (hs : (∫ w : Plane, snow w) ≤ C)
    (ht : RealBlock.count b ≤ U)
    (T : Set ℝ) (hm : MeasurableSet T) (hf : volume T ≠ ⊤) (hl : volume.real T ≤ Q)
    (hc : ∀ y, b.Active y → y ∈ T)
    (hp : ∀ y, b.Active y → physical b.D (b.F y) 227 ≤ F₀)
    (ha : ∀ s ∈ b.levels, ∀ y, b.Active y → ∀ w : Plane,
      ‖atom23 (s*b.P) b.X b.sgn b.D b.S (b.F y) b.A b.φ 224 w‖ ≤ B*(1+‖w‖)^224) :
    ‖b.block‖ ≤ Q * (U * (B * (F₀*C))) := by
  let G₀ := U * (B * (F₀*C))
  have hg : 0 ≤ G₀ := by unfold G₀; positivity
  have hi : Integrable (T.indicator fun _ => G₀) :=
    (integrableOn_const hf).integrable_indicator hm
  rw [b.integral_eq]
  refine le_trans ?_ (show (∫ y, T.indicator (fun _ => G₀) y) ≤ Q*G₀ by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hl hg)
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  by_cases h : b.Active y
  · rw [Set.indicator_of_mem (hc y h)]
    rw [invert_level (Int.natAbs_pos.mpr b.hr) (show 0 < b.P from Nat.mul_pos b.hj b.hv) _ _ _ _ _ _ _ _ b.hk]
    let G := fun s => (moebius s:ℂ) *
      triple23 b.D b.S (b.K.image (·*b.P)) (b.F y) (entry23 (s*b.P) b.X b.sgn b.A b.φ)
    have he : ∑ s ∈ b.r.natAbs.divisors, G s = ∑ s ∈ b.levels.attach, G s.val := by
      rw [sum_attach b.levels G,Strip23.levels]
      symm
      apply sum_subset (filter_subset _ _)
      intro s hs hn
      have hz : moebius s = 0 := Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hs,he⟩)
      simp [G,hz]
    change ‖∑ s ∈ b.r.natAbs.divisors, G s‖ ≤ _
    rw [he]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (show 0 ≤ B*(F₀*C) by positivity))
    rw [RealBlock.count,sum_mul]
    apply sum_le_sum
    intro s _
    unfold G
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (plane48 b s.val (b.F y) (ha _ s.property y h)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp y h) hs
      (integral_nonneg (fun w => by unfold snow; positivity)) hF) hB
  · rw [b.inactive y h,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hg) _
end MX48
