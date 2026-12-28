import Window25
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


def slack (ε : ℝ) (H : ℕ) := (H:ℝ)^(ε/600)
def spread (ε β : ℝ) (H : ℕ) := slack ε H * (H:ℝ)^β
theorem ready {ε β : ℝ} (he : 0 < ε) (hb : 0 ≤ β) (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, 1 ≤ (H:ℝ) ∧ C ≤ slack ε H ∧
      Budget H (slack ε H) (spread ε β H) := by
  have hx : 0 < ε/600 := by positivity
  have ht := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,soft_eventually hx,ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (1+3^208))] with H hH h₁ h₂ h₃
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  exact ⟨h,h₂,h₁,h₃,one_le_mul_of_one_le_of_one_le h₁.big
    (Real.one_le_rpow h hb)⟩

theorem absorb {H : ℕ} {ε β : ℝ} (he : 0 < ε) (h : 1 ≤ (H:ℝ))
    {a m : ℕ} (ha : a+m ≤ 600) :
    (slack ε H)^a*(spread ε β H)^m ≤ (H:ℝ)^(ε+m*β) := by
  have h₀ : 0 < (H:ℝ) := by linarith
  rw [spread,mul_pow,← mul_assoc,← pow_add,slack,← Real.rpow_mul_natCast h₀.le,
    ← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀]
  apply Real.rpow_le_rpow_of_exponent_le h
  have h' : (a:ℝ)+m ≤ 600 := by exact_mod_cast ha
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h' he.le]

theorem slow_log {ε : ℝ} (he : 0 < ε) (c : ℝ) (n : ℕ) :
    ∀ᶠ H : ℕ in atTop, c * (Real.log H)^n ≤ slack ε H := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (show 0 < ε/1200/(n+1:ℝ) by positivity)).bound
      (show (0:ℝ)<1 by norm_num))
  have hu := (tendsto_rpow_atTop (show 0 < ε/1200 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht,hu.eventually (eventually_ge_atTop c),eventually_ge_atTop 1] with H hx hc h
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast h
  have h₂ : 0 < (H:ℝ) := by linarith
  change ‖Real.log H‖ ≤ 1 * ‖(H:ℝ)^(ε/1200/(n+1:ℝ))‖ at hx
  rw [Real.norm_of_nonneg (Real.log_nonneg h₁),one_mul,Real.norm_of_nonneg (by positivity)] at hx
  change c ≤ (H:ℝ)^(ε/1200) at hc
  apply (mul_le_mul hc (pow_le_pow_left₀ (Real.log_nonneg h₁) hx n)
    (pow_nonneg (Real.log_nonneg h₁) n) (by positivity)).trans
  rw [← Real.rpow_mul_natCast h₂.le,← Real.rpow_add h₂,slack]
  apply Real.rpow_le_rpow_of_exponent_le h₁
  field_simp
  linarith

end Estimate
end MX19
