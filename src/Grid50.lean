import Exponent50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


theorem discretize {ι : Type} {S : Finset ι} {g h a : ι → ℝ} {B C D E : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hb : B ≤ D) (hd : (S.card:ℝ) ≤ D)
    (ha : ∀ k ∈ S, 0 ≤ a k ∧ a k ≤ C) (hh : ∀ k ∈ S, g k ≤ h k + E) :
    B * (∑ k ∈ S, a k*g k/16) ≤
    B * (∑ k ∈ S, a k*h k/16) + D*(D*C*E) := by
  have hD := hB.trans hb
  apply le_trans (b:=B * ∑ k ∈ S, (a k*h k/16+C*E))
  · apply mul_le_mul_of_nonneg_left _ hB
    apply sum_le_sum
    intro k hk
    obtain ⟨hl,hu⟩ := ha k hk
    linarith [mul_le_mul_of_nonneg_left (hh k hk) hl,
      mul_le_mul_of_nonneg_right hu hE,mul_nonneg hC hE]
  rw [sum_add_distrib,mul_add,sum_const,nsmul_eq_mul,←mul_assoc (S.card:ℝ)]
  exact add_le_add le_rfl (mul_le_mul hb (by gcongr) (by positivity) hD)
theorem good_count (H i : ℕ) (hw : 0 < W) (X t : ℕ) :
    ((((lab H i).grid hw).prune X).good (Labels.lower H) t).card ≤ (2*W)^4 := by
  apply (card_filter_le _ _).trans
  apply (((lab H i).grid hw).prune X).count.trans
  change ({i} : Finset ℕ).card * (2*W)^4 ≤ _
  simp

def width (H : ℕ) := ⌈(logScale H)^40⌉₊
theorem growth (n : ℕ) (c : ℝ) : ∀ᶠ H : ℕ in atTop, c * (Real.log H)^n ≤ T H := by
  have h := slow_log (by norm_num : (0:ℝ)<600*(1/10000)) c n
  unfold slack at h
  norm_num at h
  exact eventually_atTop.mpr h

theorem log_le : ∀ᶠ H : ℕ in atTop,
    0 < width H ∧ (width H:ℝ) ≤ T H ∧ (logScale H)^2 ≤ T H ∧
    ((indices H).card:ℝ) ≤ T H ∧ ∀ X B, ((bands (moduli H X B)).card:ℝ) ≤ T H := by
  filter_upwards [growth 40 (2^40+1),growth 2 4,growth 4 ((1/log 2+1)^4),
    growth 1 (1/log 2+1),eventually_ge_atTop 2,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H h₁ h₂ h₃ h₄ hh h
  change 1 ≤ log H at h
  have hx : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hc : 0 < log 2 := log_pos (by norm_num)
  have hl : 0 < logScale H := by rw [logScale,log_mul (by norm_num) (by linarith)];linarith
  have hu : logScale H ≤ 2*log H := by
    rw [logScale,log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hk : (Nat.log 2 H:ℝ)+1 ≤ (1/log 2+1)*log H := by
    rw [←natFloor_logb_natCast]
    push_cast
    have hv := Nat.floor_le (show 0 ≤ logb 2 H from logb_nonneg (by norm_num) (by linarith))
    simp only [logb,div_eq_mul_inv] at hv ⊢
    linarith
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_,?_,?_⟩
  · apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (logScale H)^40)).le.trans
    have ht := pow_le_pow_left₀ hl.le hu 40
    rw [mul_pow] at ht
    linarith [one_le_pow₀ h (n:=40)]
  · linarith [pow_le_pow_left₀ hl.le hu 2]
  · apply (Nat.cast_le.mpr (counted H)).trans
    push_cast
    apply le_trans (pow_le_pow_left₀ (by positivity) hk 4)
    rw [mul_pow]
    exact h₃
  intro X B
  have he : bands (moduli H X B) ⊆ range (Nat.log 2 H+1) := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hq).1).2))
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_range]; push_cast
  rw [pow_one] at h₄
  exact hk.trans h₄

end MX50
