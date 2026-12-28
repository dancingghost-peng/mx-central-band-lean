import Kernel28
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
def pl (x : ℝ) (a : ℂ) := Complex.exp (a * (Real.log x:ℂ))
theorem pl_ne (x : ℝ) (a : ℂ) : pl x a ≠ 0 := Complex.exp_ne_zero _
theorem pl_pow {x : ℝ} (h : 0 < x) (a : ℂ) : pl x a = (x:ℂ)^a := by
  rw [pl,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le,mul_comm]
theorem pl_mul (x : ℝ) (a b : ℂ) : pl x a * pl x b = pl x (a+b) := by
  rw [pl,pl,pl,← Complex.exp_add,add_mul]
theorem pl_neg (x : ℝ) (a : ℂ) : pl x (-a) = (pl x a)⁻¹ := by
  rw [pl,pl,neg_mul,Complex.exp_neg]
theorem pl_nat {x : ℝ} (h : 0 < x) (n : ℕ) : pl x n = (x:ℂ)^n := by
  rw [pl_pow h,Complex.cpow_natCast]
theorem pl_one {x : ℝ} (h : 0 < x) : pl x 1 = (x:ℂ) := by rw [pl_pow h,Complex.cpow_one]
theorem pl_norm {x : ℝ} (h : 0 < x) (a : ℂ) : ‖pl x a‖ = x^a.re := by
  rw [pl_pow h,Complex.norm_cpow_eq_rpow_re_of_pos h]
def lx (r x : ℝ) := Complex.exp (-((r:ℂ)*x))
def lk (a : ℂ) (r x : ℝ) := pl x (a-1)*lx r x
theorem lk_meas (a : ℂ) : Measurable (Function.uncurry (lk a)) := by
  unfold Function.uncurry lk pl lx;fun_prop
theorem lk_value {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    (∫ x in Set.Ioi (0:ℝ), lk a r x) = pl r (-a)*Complex.Gamma a := by
  have e : (1/(r:ℂ))^a = pl r (-a) := by
    rw [one_div,← Complex.ofReal_inv,← pl_pow (inv_pos.mpr hr),pl,pl,
      Real.log_inv,Complex.ofReal_neg,mul_neg,neg_mul]
  rw [← e,← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [lk,pl_pow hx];rfl
theorem lk_norm (a : ℂ) (r : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖lk a r x‖ = x^(a.re-1)*Real.exp (-(r*x)) := by
  rw [lk,lx,norm_mul,pl_norm hx,Complex.norm_exp];simp
theorem lk_integral {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (lk a r) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < a.re-1 by linarith) zero_lt_one hr
  simp only [Real.rpow_one,neg_mul] at h
  apply h.mono' (show Measurable (lk a r) by unfold lk pl lx;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (lk_norm _ _ hx).le
theorem lk_mass {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    (∫ x in Set.Ioi (0:ℝ), ‖lk a r x‖) = (1/r)^a.re * Real.Gamma a.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => lk_norm _ _ hx)

end Spec

end Estimate
end MX19
