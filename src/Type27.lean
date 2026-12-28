import Heat27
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

def hk (T : ℝ) (z : ℂ) :=
  Complex.exp (-((z / (T:ℂ))^2)) *
    ∏ j ∈ range 41, (z^2 + ((j:ℂ)+1/2)^2)

theorem hk_real (T x : ℝ) : hk T x = (testT T x:ℂ) := by
  unfold hk testT
  push_cast
  rfl

theorem hk_even (T : ℝ) (z : ℂ) : hk T (-z) = hk T z := by
  simp [hk,neg_div]
theorem hk_zero (T : ℝ) (m : ℕ) (hm : (m:ℝ)+1/2 < 10) :
    hk T (((m:ℂ)+1/2)*Complex.I) = 0 := by
  have h : m ∈ range 41 := mem_range.mpr (by exact_mod_cast
    (show (m:ℝ) < 41 by linarith))
  unfold hk
  rw [prod_eq_zero h (by rw [mul_pow,Complex.I_sq];ring),mul_zero]

theorem hk_analytic (T : ℝ) : Differentiable ℂ (hk T) := by
  unfold hk;fun_prop

theorem hk_poly (z : ℂ) :
    ‖∏ j ∈ range 41, (z^2 + ((j:ℂ)+1/2)^2)‖ ≤ (42*(1+‖z‖))^82 := by
  rw [norm_prod]
  apply le_trans (b:=∏ _j ∈ range 41, (42*(1+‖z‖))^2)
  · apply prod_le_prod (by intros;positivity)
    intro i hi
    apply (norm_add_le ..).trans
    rw [norm_pow,norm_pow,show ‖(i:ℂ)+1/2‖ = (i:ℝ)+1/2 by
      rw [show (i:ℂ)+1/2 = ↑((i:ℝ)+1/2) by push_cast;rfl,
        Complex.norm_of_nonneg (by positivity)]]
    simpa using factor_real hi ‖z‖
  rw [prod_const,card_range,← pow_mul]

def admFee := (Real.exp 100 * 42^82) * (11^184 * gc 184)

theorem hk_bound {T : ℝ} (hT : 1 ≤ T) {z : ℂ} (hz : |z.im| < 10) :
    ‖hk T z‖ * (1+‖z‖)^102 ≤ admFee*T^184 := by
  have hp : 0 < T := by linarith
  let x := z.re/T
  have e : ‖Complex.exp (-((z / (T:ℂ))^2))‖ ≤ Real.exp 100 * Real.exp (-(x^2)) := by
    rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    have h : |z.im/T| ≤ 10 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];linarith
    have sq := sq_le_sq.mpr (show |z.im/T| ≤ |(10:ℝ)| by simpa)
    simp only [Complex.neg_re,pow_two,Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,x]
    nlinarith
  have b : 1+‖z‖ ≤ 11*T*(1+|x|) := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    have he : T*|x|=|z.re| := by rw [show x=z.re/T from rfl,abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
    nlinarith [abs_nonneg z.re]
  have hc : (1+|x|)^184 * Real.exp (-(x^2)) ≤ gc 184 :=
    (heat 184 x).trans (mul_le_of_le_one_right (by unfold gc;positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
  rw [hk,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul e (hk_poly z) (norm_nonneg _) (by positivity))
    (show 0 ≤ (1+‖z‖)^102 by positivity)).trans
  apply le_trans (b:=Real.exp 100 * Real.exp (-(x^2)) *
    (42*(11*T*(1+|x|)))^82 * (11*T*(1+|x|))^102)
  · gcongr
  unfold admFee
  generalize 1+|x| = w at hc ⊢
  convert mul_le_mul_of_nonneg_left hc
    (show 0 ≤ Real.exp 100 * 42^82 * 11^184 * T^184 by positivity) using 1 <;>
    ring

end Spec

end Estimate
end MX19
