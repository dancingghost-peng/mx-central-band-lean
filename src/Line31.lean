import Sieve31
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

/-- BK (11.3), conductor one, exponent 1/2; the pole is explicitly excluded. -/
def lower113 (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ t : ℝ, t ≠ 0 →
    1 ≤ Z * Real.sqrt (1+|t|) * ‖riemannZeta (1+2*Complex.I*t)‖

theorem zeta31 {K Z : ℝ} (h : lower113 Z) (hk : 2*Z ≤ K) (t : ℝ) :
    ‖recip t‖ ≤ K/2*(1+|t|) := by
  have hz := h.1
  have hp : 0 ≤ K := by linarith
  rw [recip];split
  · rw [norm_zero];positivity
  next he =>
    have e := h.2 t he
    have ht : 1 ≤ Real.sqrt (2*π) := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    have hv : 0 < ‖riemannZeta (1+2*Complex.I*t)‖ := by
      by_contra! hm; linarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ Z*Real.sqrt (1+|t|) by positivity) hm]
    rw [norm_div,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_self (by positivity) ht).trans
    rw [inv_le_iff_one_le_mul₀ hv]
    apply e.trans
    have et : Z ≤ K/2 := by linarith
    have ea : Real.sqrt (1+|t|) ≤ 1+|t| := by
      rw [Real.sqrt_le_iff];constructor
      · positivity
      · nlinarith [abs_nonneg t]
    gcongr

theorem zeta31_meas : Measurable riemannZeta := by
  have m : ContinuousOn riemannZeta ({1}ᶜ : Set ℂ) :=
    fun _ hx => (differentiableAt_riemannZeta hx).continuousAt.continuousWithinAt
  exact m.measurable_of_countable_compl (by simp)

@[fun_prop] theorem recip31_meas : Measurable recip := by
  unfold recip
  apply Measurable.ite (by simp) measurable_const
  exact (zeta31_meas.comp (show Measurable (fun t : ℝ => 1+2*Complex.I*t)
    by fun_prop)).inv.div measurable_const

@[fun_prop] theorem twist31_meas (n : ℕ) : Measurable (fun t => twist t n) := by
  apply Continuous.measurable
  unfold twist;fun_prop

@[fun_prop] theorem unit31_meas {q : ℕ} (m : DivAt q) (x : ℕ) :
    Measurable (fun u => unitLine q m u x) := by
  unfold unitLine eisen lead euler inner
  simp_rw [← Finset.sum_filter]
  fun_prop

theorem entry31_meas (T : ℝ) {q : ℕ} (m : DivAt q) (x y : ℕ) :
    AEStronglyMeasurable (fun u => rankOne T (u^2) (unitLine q m u) x y) volume := by
  apply Measurable.aestronglyMeasurable
  unfold rankOne spectralTest
  fun_prop

theorem shell_decay31 {T : ℝ} (ht : 1 ≤ T) (u : ℝ) :
    |testT T u| * ((2:ℝ)^boxJ u)^2 ≤ 16*(admFee*T^184)*(1/4:ℝ)^boxJ u := by
  have b := hk_bound ht (z:=(u:ℂ)) (by simp)
  rw [hk_real,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at b
  have g : (2:ℝ)^boxJ u ≤ 2*(1+|u|) := by
    by_cases e : boxJ u = 0
    · rw [e,pow_zero];linarith [abs_nonneg u]
    have he := shell_low u e
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    linarith
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show (4:ℝ)^boxJ u = ((2:ℝ)^boxJ u)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,
    mul_assoc,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤16))
  rw [mul_left_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) g (2+2)).trans
  rw [mul_pow,show (2:ℝ)^(2+2:ℕ) = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)

theorem line_int31 {T K : ℝ} (ht : 1 ≤ T) (hk : 0 ≤ K)
    (hz : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)) {q x : ℕ} (m : DivAt q) (hx : 0 < x) :
    Integrable (fun u => rankOne T (u^2) (unitLine q m u) x x) := by
  let A := priceEntry q m.val x K
  apply ((int_price m).const_mul (A^2*(16*(admFee*T^184)))).mono' (entry31_meas T m x x)
  filter_upwards with u
  have p : ‖unitLine q m u x‖ ≤ A*2^boxJ u := estimate_eis hx m hk (hz u)
  rw [rankOne,real_test,norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,← sq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p 2) (abs_nonneg _)).trans
  rw [mul_pow,mul_left_comm,mul_assoc (A^2)]
  exact mul_le_mul_of_nonneg_left (shell_decay31 ht u) (sq_nonneg _)
end Spec

end Estimate
end MX19
