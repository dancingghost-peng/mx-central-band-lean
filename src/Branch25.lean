import Primitive25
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

variable {q X H P s M r : ℕ} {D S : Finset ℕ} {G W Y Z U T V : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}
theorem thin_cap {J A : ℝ} {δ : ℕ} (hu : 1 ≤ U) (hu' : A ≤ U*J)
    (hj : J ≤ δ) (hd : 0 < δ) (hy : 0 < Y) (_hz : 0 < Z)
    (h : J*(Real.sqrt s*(2*max Y Z)/P) ≤ 1) :
    thinFee A Y Z δ s P ≤ 2*U := by
  rw [thinFee,mul_add,mul_one_div,two_mul U]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    exact hu'.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  apply (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ Real.sqrt s*(2*max Y Z)/P)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h

def raw25 (U T V : ℝ) := U^24*T^200*V^16
theorem keep_cap (z : soft H U) (ht : 1 ≤ T) (hv : 1 ≤ V) (hm : M ≤ H^16)
    (hx : X ≤ H^16) {C : ℝ} (hn : 0 ≤ C) (hc : C ≤ U) :
    nOld M X * (C^2*priceK U T V) ≤ raw25 U T V := by
  have h := z.big
  have g := z.old hm hx
  unfold priceK raw25
  apply le_trans (b:=U^3 * (U^2 * (U^16*T^184*V^16)))
  · gcongr
  rw [show U^3 * (U^2 * (U^16*T^184*V^16)) = U^21*T^184*V^16 by ring]
  gcongr <;> norm_num

theorem small_cap (z : soft H U) (ht : 1 ≤ T) (hv : 1 ≤ V) (hm : M ≤ H^16)
    (hx : X ≤ H^16) {C C₀ A : ℝ} (hn : 0 ≤ C₀) (hc : C₀ ≤ U) (ha : 0 ≤ A)
    (hl : 0 ≤ C) (he : C ≤ U^4*T^2) (hb : A ≤ 2*U) :
    nOld M X * (C₀^2*(C*A)) ≤ raw25 U T V := by
  have h := z.big
  have g := z.old hm hx
  have h₂ : 2 ≤ U := by linarith [z.1]
  unfold raw25
  apply le_trans (b:=U^3 * (U^2 * (U^4*T^2*(U*U))))
  · have hg := hb.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    gcongr
  rw [show U^3 * (U^2 * (U^4*T^2*(U*U))) = U^11*T^2 by ring]
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ U^24*T^200) (one_le_pow₀ hv))
  gcongr <;> norm_num

theorem eis_cap (z : soft H U) (ht : 1 ≤ T) (hv : 1 ≤ V) (hm : M ≤ H^16) :
    (U*T*U*U)^2*M.divisors.card ≤ raw25 U T V := by
  have h := z.big
  apply (mul_le_mul_of_nonneg_left (z.tau hm) (sq_nonneg (U*T*U*U))).trans
  rw [show (U*T*U*U)^2*U = U^7*T^2 by ring]
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ U^24*T^200) (one_le_pow₀ hv))
  gcongr <;> norm_num
end Estimate
end MX19
