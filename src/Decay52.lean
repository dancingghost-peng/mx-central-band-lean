import Mass52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50

def Z : ℝ := ∑' i : ℤ, zz i
theorem Z_nonneg : 0 ≤ Z := tsum_nonneg (fun _ => by unfold zz; positivity)

theorem telescope (p : Test) {L Q c S C : ℝ} (m : ℕ)
    (hc : 0 < c) (hs : 0 < S)
    (h : derivMass p (m+2) ≤ C*Q*(Q⁻¹^(m+2)*L^(m+2))) :
    highFee p c S m*c*Z ≤ C*Z*c^2*Q⁻¹*L^2*(L*c/(Q*S))^m := by
  unfold highFee
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le)
      (by positivity : 0 ≤ (c/S)^m)) hc.le) Z_nonneg)
  simp only [pow_add,mul_pow,div_eq_mul_inv,mul_inv,inv_pow]
  by_cases hq : Q = 0
  · simp [hq]
  apply le_of_eq
  field_simp
end MX52
