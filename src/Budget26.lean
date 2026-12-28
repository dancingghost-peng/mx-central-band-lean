import Regular26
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

namespace Spec

variable {H X : ℕ} {ε K : ℝ}
def price (K ε : ℝ) (n : ℕ) := K*(n:ℝ)^(allowance ε)
structure Enough (H : ℕ) (ε K : ℝ) : Prop where
  up : 1 ≤ H
  zero : 0 ≤ K
  pos : 0 < ε
  big : 64 ≤ slack ε H
  size : ∀ m ≤ H^16, price K ε m ≤ slack ε H
  tau : ∀ m ≤ H^16, K*m.divisors.card ≤ slack ε H
  bands : ∀ m ≤ H^16, ((groups m).card:ℝ) ≤ slack ε H

theorem enough (he : 0 < ε) (hk : 0 ≤ K) : ∀ᶠ H : ℕ in atTop, Enough H ε K := by
  have ha : 0 < ε/1200 := by positivity
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop K),
    small_divisors ha 16,soft_eventually (show 0 < ε/600 by positivity),bits16_cost he]
    with H hu ht hd hs hl
  change K ≤ (H:ℝ)^(ε/1200) at ht
  have h : (H:ℝ)^(ε/1200)*(H:ℝ)^(ε/1200) = slack ε H := by
    rw [← Real.rpow_add (by positivity),slack,show ε/1200+ε/1200=ε/600 by ring]
  refine ⟨hu,hk,he,hs.1,?_,?_,?_⟩
  · intro m hm
    have hm' : (m:ℝ) ≤ (H:ℝ)^16 := by exact_mod_cast hm
    unfold price
    rw [← h]
    apply mul_le_mul ht _ (by positivity) (by positivity)
    apply (Real.rpow_le_rpow (by positivity) hm'
      (show 0 ≤ allowance ε by unfold allowance;positivity)).trans
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact le_of_eq (congrArg (fun x : ℝ => (H:ℝ)^x) (by unfold allowance; push_cast; ring))
  · intro m hm
    rw [← h]
    exact mul_le_mul ht (hd m hm) (by positivity) (by positivity)
  · intro m hm
    apply le_trans _ hl
    rw [groups,card_range,bits16]
    push_cast
    linarith [Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=2) hm)]

theorem Enough.regular (h : Enough H ε K) (hx : X ≤ H^16) (T : ℝ) :
    (groups X).card*Spec.regular K T (allowance ε) X ≤ (slack ε H)^4*T^2 := by
  have hu := h.big
  have hk := h.zero
  rw [Spec.regular, ← mul_assoc,mul_assoc _ K,← price,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (b:=slack ε H * slack ε H * slack ε H)
  · have := h.size X hx
    have := h.bands X hx
    unfold price at *
    gcongr
    linarith
  have hh : 1 ≤ slack ε H := by linarith
  simpa only [pow_succ,pow_zero,one_mul] using pow_le_pow_right₀ hh (by decide : 3 ≤ 4)

end Spec

end Estimate
end MX19
