import Mid28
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

def loss (y : ℝ) := min 1 (y^(-(1/3):ℝ))
theorem avg_angular {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖arcF (argC (Real.log y)) t‖ ≤ 22*(1+4*|t|)*loss y := by
  let w := 4*π*y
  have e : arcF (argC (Real.log y)) t = ∫ x in (0:ℝ)..π, angular w t x := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,← setIntegral_congr_set Ioo_ae_eq_Ioc]
    unfold arcF
    apply integral_congr_ae
    filter_upwards with x
    simp only [argC,angF,angular,← Complex.ofReal_exp,Real.exp_log hy,w,
      Complex.ofReal_cos,Complex.ofReal_mul,Complex.ofReal_ofNat,angZ,angleP,orderP]
  rw [e,loss]
  rcases le_total y 1 with h|h
  · rw [min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy h (by norm_num)),mul_one]
    exact (angle_triv le_rfl le_rfl Real.pi_pos.le w t).trans (by linarith [Real.pi_le_four,abs_nonneg t])
  let d := y^(-(1/3):ℝ)
  have hd : 0 < d := by unfold d;positivity
  have hk : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hu : d ≤ π-d := by linarith [Real.two_le_pi]
  have hp : π-d ≤ π := by linarith
  have hr : y*d^3=1 := by
    unfold d
    rw [← Real.rpow_mul_natCast hy.le,show (-(1/3):ℝ)*↑(3:ℕ) = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hy.ne']
  have hw : 0 < w := by unfold w;positivity
  have hyw : y ≤ w := le_mul_of_one_le_left hy.le (by linarith [Real.two_le_pi])
  have hmid := (mul_le_mul_of_nonneg_right hyw (norm_nonneg _)).trans (middle_est hw hd hk t)
  have m : ‖∫ x in d..(π-d), angular w t x‖ ≤ 20*(1+4*|t|)*d := by
    apply le_of_mul_le_mul_left _ hy
    apply hmid.trans
    rw [div_le_iff₀ (by positivity : 0 < d^2)]
    exact le_of_eq (by linear_combination -20*(1+4*|t|)*hr)
  rw [min_eq_right hk,← intervalIntegral.integral_add_adjacent_intervals
    ((angle_int le_rfl hp (hd.le.trans hu) w t)) (angle_int (by linarith) le_rfl hp w t)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (angle_int le_rfl (hu.trans hp) hd.le w t)
    (angle_int hd.le hp hu w t)]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans
    (add_le_add (angle_triv le_rfl (hu.trans hp) hd.le w t) m))
    (angle_triv (by linarith) le_rfl hp w t)).trans
  change _ ≤ 22*(1+4*|t|)*d
  nlinarith [mul_nonneg hd.le (abs_nonneg t)]

end Spec

end Estimate
end MX19
