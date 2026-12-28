import Series28
import Mathlib.Analysis.Complex.PhragmenLindelof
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
open Set

open scoped Topology
theorem half_bounds (z : ℂ) (hz : z.re = 1/2) :
    ‖Complex.Gamma z‖ ≤ 3 * Real.exp (-expo z.im) ∧
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (expo z.im) := by
  have h := half z hz
  have h1 : Real.exp (expo z.im)^2 ≤ 2*Real.cosh (π*z.im) ∧
      Real.cosh (π*z.im) ≤ Real.exp (expo z.im)^2 := by
    rw [sq,← Real.exp_add,show expo z.im+expo z.im = |π*z.im| by
      rw [abs_mul,abs_of_pos Real.pi_pos];unfold expo;ring,← Real.cosh_abs (π*z.im),Real.cosh_eq]
    have e := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg (π*z.im)))
    constructor <;> linarith [Real.exp_pos (-|π*z.im|)]
  constructor
  · rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left h1.1 (sq_nonneg _)).trans
    linarith [Real.pi_le_four]
  · rw [norm_inv]
    apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (norm_pos_iff.mpr
      (Complex.Gamma_ne_zero_of_re_pos (by rw [hz];norm_num))) _)]
    apply le_trans (b:=π) (by linarith [Real.two_le_pi])
    rw [mul_comm (_ ^ 2) (‖Complex.Gamma z‖ ^ 2)]
    exact (le_of_eq h.symm).trans (mul_le_mul_of_nonneg_left h1.2 (sq_nonneg _))

theorem step_bounds (z : ℂ) (n : ℕ) (hz : z.re = 1/2+n) :
    ‖z‖ ≤ ((n:ℝ)+1)*cap z.im ∧ ‖z⁻¹‖ ≤ 3*(cap z.im)⁻¹ := by
  have h := Complex.re_le_norm z
  rw [hz] at h
  have hp : 0 < ‖z‖ := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  constructor
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hz,abs_of_pos (by positivity),cap]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (abs_nonneg z.im)]
  · rw [norm_inv,← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hp (cap_pos _),one_mul,cap]
    linarith [Complex.abs_im_le_norm z,(Nat.cast_nonneg (α:=ℝ) n)]

end Spec

end Estimate
end MX19
