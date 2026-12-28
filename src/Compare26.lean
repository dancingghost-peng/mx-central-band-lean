import Literature26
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
def printed (D : Finset ℕ) (H P r : ℕ) (J B₀ F₀ F B : ℝ) :=
  (1+Real.sqrt (Real.sqrt H)/J)*Real.sqrt (D.card*F) *
    (1+Real.sqrt (D.card*(F+r*B)/P)) * exceptional F B (B₀*F₀)

theorem move_scale {X H P J C : ℝ} (hX : X ≤ 2*H) (hx : 0 ≤ X)
    (hp : 0 < P) (hj : 0 < J) (hJ : J^2 ≤ 2*P) (hc : 2 ≤ C) :
    1+Real.sqrt (Real.sqrt X / P) ≤ C*(1+Real.sqrt (Real.sqrt H)/J) := by
  have hh : 0 ≤ H := by linarith
  have hn : 0 < C := by linarith
  have ha : Real.sqrt X ≤ 2*Real.sqrt H := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hh]
    linarith
  have hb : Real.sqrt (Real.sqrt X / P) ≤ C*(Real.sqrt (Real.sqrt H)/J) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,div_pow,Real.sq_sqrt (Real.sqrt_nonneg _),
      ← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    apply (mul_le_mul ha hJ (sq_nonneg _) (by positivity)).trans
    have h4 : 4 ≤ C^2 := by nlinarith
    exact le_trans (le_of_eq (by ring : 2*Real.sqrt H*(2*P) = 4*Real.sqrt H*P))
      (by gcongr)
  linarith

theorem exc_scale {Y Z R R₀ C : ℝ} (hy : 0 < Y) (hz : 0 < Z) (hr : 0 ≤ R)
    (hR : 0 ≤ R₀) (hc : 2 ≤ C) (h : R₀ ≤ C*R) :
    exceptional Y Z R₀ ≤ C * exceptional Y Z R := by
  have hn : 0 < C := by linarith
  have hh : (R₀/(Z*Y))^(7/64:ℝ) ≤ C*(R/(Z*Y))^(7/64:ℝ) := by
    apply le_trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right h (show 0 ≤ Z*Y by positivity)) (by norm_num : (0:ℝ) ≤ 7/64))
    rw [mul_div_assoc,Real.mul_rpow hn.le (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ C by linarith) (show (7/64:ℝ) ≤ 1 by norm_num)
  unfold exceptional
  linarith

theorem scale_printed (D : Finset ℕ) (H X P r : ℕ) {J B₀ F₀ Y Z R₀ C : ℝ}
    (hx : (X:ℝ) ≤ 2*H) (hp : 0 < P) (hj : 0 < J) (hJ : J^2 ≤ 2*P) (hc : 2 ≤ C)
    (hy : 0 < Y) (hz : 0 < Z) (hr : 0 ≤ B₀*F₀) (hR : 0 ≤ R₀) (h : R₀ ≤ C*(B₀*F₀)) :
    C * (target D X P r Y Z * exceptional Y Z R₀) ≤ C^3 * printed D H P r J B₀ F₀ Y Z := by
  have hh := move_scale hx (by positivity) (by positivity) hj hJ hc
  have he := exc_scale hy hz hr hR hc h
  have hn : 0 < C := by linarith
  have ht : 0 ≤ exceptional Y Z R₀ := by unfold exceptional; positivity
  unfold target printed
  apply le_trans (b:=C * ((C*(1+Real.sqrt (Real.sqrt H)/J))*Real.sqrt (D.card*Y)*
     (1+Real.sqrt (D.card*(Y+r*Z)/P)) * (C * exceptional Y Z (B₀*F₀))))
  · gcongr
  · exact le_of_eq (by ring)

end Spec

end Estimate
end MX19
