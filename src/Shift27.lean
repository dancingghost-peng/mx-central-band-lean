import Stirling27
import Dual27
import KernelPrice27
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

def outer (s : ℂ) := Complex.I / (2*π) * powerPi s
def integrand (T : ℝ) (s : ℂ) (v : ℝ) :=
  outer s * quotient s v * (hk T (tau v)*tau v)
def mell (T : ℝ) (s : ℂ) := ∫ v : ℝ, integrand T s v
def priceM (K : ℝ) := (2*π)^7 * K^3 * 2^20 * admFee

theorem out_cost {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) : ‖outer s‖ ≤ (2*π)^7 := by
  rw [outer,norm_mul,norm_div,Complex.norm_I,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,show ‖(2:ℂ)‖ = 2 by norm_num,powerPi,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
  have ht : 1 ≤ 2*π := by have := Real.two_le_pi;linarith
  apply (mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le zero_lt_one ht |>.trans
    (by norm_num : 1/(1:ℝ) ≤ 1))).trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast;linarith [hs.1])

theorem shifted_test {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    ‖hk T (tau v) * tau v‖ * cap v^24 ≤ admFee*T^184 := by
  have a : |(tau v).im| < 10 := by norm_num [tau,kappa]
  have b : cap v ≤ 1+‖tau v‖ := by
    have h := Complex.abs_re_le_norm (tau v)
    rw [show (tau v).re = v by simp [tau]] at h
    exact add_le_add le_rfl h
  rw [norm_mul,mul_assoc]
  apply le_trans _ (hk_bound hT a)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hv := cap_pos v
  apply le_trans (b:= (1+‖tau v‖)*(1+‖tau v‖)^24)
  · exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_left₀ hv.le b _)
      (by positivity) (by positivity)
  · rw [← pow_succ']
    exact pow_le_pow_right₀ (by simp) (by decide)

theorem integrand_cost {T K : ℝ} (hT : 1 ≤ T) (b : Stirling K)
    {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) (v : ℝ) :
    ‖integrand T s v‖ ≤ (priceM K*T^184 * cap s.im^(s.re-1)) * (1+‖v‖)^(-(4:ℝ)) := by
  have hc := cap_pos v
  have hd := cap_pos s.im
  have hk' := b.nn
  rw [integrand,norm_mul,norm_mul,Real.norm_eq_abs,
    show 1+|v|=cap v from rfl,Real.rpow_neg hc.le,
    show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (out_cost hs)
    (quotient_price b hs v) (norm_nonneg _) (by positivity)) (norm_nonneg _)) (by positivity)).trans
  have h := mul_le_mul_of_nonneg_left (shifted_test hT v)
    (show 0 ≤ (2*π)^7*K^3*2^20*cap s.im^(s.re-1) by positivity)
  unfold priceM
  convert h using 1 <;> ring

theorem mell_bound {T K : ℝ} (hT : 1 ≤ T) (b : Stirling K)
    {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) :
    ‖mell T s‖ ≤ (priceM K*T^184 * cap s.im^(s.re-1)) * lineFee := by
  rw [lineFee,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_one_add_norm (E:=ℝ) (μ:=volume)
    (r:=4) (by norm_num)).const_mul _)
  exact Filter.Eventually.of_forall (integrand_cost hT b hs)

end Spec

end Estimate
end MX19
