import Small27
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
theorem shifted_test4 {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    ‖hk T (shifted4 v) * shifted4 v‖ * cap v^4 ≤ admFee*T^184 := by
  have a : |(shifted4 v).im| < 10 := by norm_num [shifted4]
  have b : cap v ≤ 1+‖shifted4 v‖ := by
    have h := Complex.abs_re_le_norm (shifted4 v)
    rw [show (shifted4 v).re = v by simp [shifted4]] at h
    exact add_le_add le_rfl h
  rw [norm_mul,mul_assoc]
  apply le_trans _ (hk_bound hT a)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hv := cap_pos v
  apply le_trans (b:= (1+‖shifted4 v‖)*(1+‖shifted4 v‖)^4)
  · exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_left₀ hv.le b _)
      (by positivity) (by positivity)
  · rw [← pow_succ']
    exact pow_le_pow_right₀ (by simp) (by decide)


theorem neg_gamma {K : ℝ} (st : Stirling K) (u : ℝ) :
    ‖(Complex.Gamma ((17:ℂ)/2+orderP u))⁻¹‖ * ‖(Real.cosh (π*u):ℂ)⁻¹‖ ≤ K*2 := by
  have hb := st.lower ((17:ℂ)/2+orderP u) (by norm_num [orderP])
  have hn := st.nn
  have h : expo ((17:ℂ)/2+orderP u).im = |π*u| := by
    simp [expo,orderP,abs_mul,abs_of_pos Real.pi_pos];ring
  rw [h] at hb
  have hp : cap ((17:ℂ)/2+orderP u).im ^ (-(((17:ℂ)/2+orderP u).re-1/2)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · simp [cap]
    · norm_num [orderP]
  rw [norm_inv (↑(Real.cosh (π*u)):ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _),← div_eq_mul_inv,
    div_le_iff₀ (Real.cosh_pos _)]
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn hp) (by positivity))
  rw [mul_assoc,← Real.cosh_abs,Real.cosh_eq]
  apply mul_le_mul_of_nonneg_left _ hn
  linarith [Real.exp_pos (-|π*u|)]

theorem neg_int {T K : ℝ} (hT : 1 ≤ T) (st : Stirling K) : Integrable (negQ T) := by
  let r := Complex.I / π * (↑(2*π:ℝ):ℂ)^8 / Real.sqrt π
  have cm : Continuous (negQ T) := by
    have cg : Continuous (fun u : ℝ => (Complex.Gamma ((17:ℂ)/2+orderP u))⁻¹) :=
      Complex.differentiable_one_div_Gamma.continuous.comp (f:=fun u : ℝ => (17:ℂ)/2+orderP u)
        (by unfold orderP;fun_prop)
    have ch : Continuous (hk T) := (hk_analytic T).continuous
    have cn : ∀ u : ℝ, (Real.cosh (π*u):ℂ) ≠ 0 := fun u => by exact_mod_cast (Real.cosh_pos _).ne'
    unfold negQ shifted4
    fun_prop (disch:=assumption)
  apply ((integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=4) (by norm_num)).const_mul
    (‖r‖*(K*2)*(admFee*T^184))).mono' cm.aestronglyMeasurable
  filter_upwards with u
  have hk' := st.nn
  have hu := cap_pos u
  rw [negQ,mul_assoc r,norm_mul,norm_mul,norm_mul,Real.norm_eq_abs,
    show 1+|u|=cap u from rfl,Real.rpow_neg hu.le,show (4:ℝ)=↑(4:ℕ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (neg_gamma st u) (norm_nonneg _))
    (shifted_test4 hT u) (by positivity) (by positivity)

end Spec

end Estimate
end MX19
