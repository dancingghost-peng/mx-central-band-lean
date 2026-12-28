import Smooth23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18


def derivMass (p : Test) (m : ℕ) := ∫ x : ℝ, ‖((Test.diff^[m]) p).f x‖

theorem homogeneous (p : Test) (m : ℕ) (w : ℝ) :
    ‖w‖^m * ‖𝓕 p.f w‖ ≤ derivMass p m := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero,one_mul,Real.fourier_real_eq]
    apply (norm_integral_le_integral_norm _).trans
    simp only [derivMass,Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,
      Function.iterate_zero_apply,le_refl]
  | succ m ih =>
    have h : 𝓕 p.diff.f w = Test.κ*w*𝓕 p.f w :=
      congrFun (Real.fourier_deriv p.int (p.sm.differentiable (by simp)) p.diff.int) w
    have hk : 1 ≤ ‖Test.κ‖ := by
      simp [Test.κ,abs_of_pos Real.pi_pos]
      linarith [Real.two_le_pi]
    have h' := ih p.diff
    rw [h,norm_mul,norm_mul,Complex.norm_real] at h'
    have he : derivMass p (m+1) = derivMass p.diff m := by
      simp only [derivMass,Function.iterate_succ_apply]
    rw [he,pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) hk) (norm_nonneg _)) (by positivity)) h'

theorem derivMass_nonneg (p : Test) (m : ℕ) : 0 ≤ derivMass p m :=
  integral_nonneg fun _ => norm_nonneg _
end MX19
