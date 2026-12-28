import KInt30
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
theorem sch_der {x : ℝ} (hx : 0 < x) (v : ℂ) (r : ℝ) :
    HasDerivAt (fun a => sch v a x) (-sch (v-1) r x) r := by
  have e := (((hasDerivAt_id' r).ofReal_comp.mul_const (↑(x⁻¹):ℂ)).neg.cexp).const_mul (lk v 1 x)
  have u : sch v r x = sch (v-1) r x * (x:ℂ) := by simpa using sch_rec hx (v-1) r
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  convert! e using 1
  rw [Complex.ofReal_one]
  change -sch (v-1) r x = lk v 1 x * (lx r x⁻¹ * -(1*↑(x⁻¹)))
  rw [← mul_assoc,Complex.ofReal_inv]
  change -sch (v-1) r x = sch v r x * _
  rw [u]
  field_simp

theorem intK_der (v : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (intK v) (-intK (v-1) r) r := by
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=sch v) (F':=fun r x => -sch (v-1) r x)
    (Ioi_mem_nhds (half_lt_self hr))
    (Eventually.of_forall fun a => (sch_meas v a).aestronglyMeasurable)
    (sch_int v hr) (sch_meas (v-1) r).neg.aestronglyMeasurable
    (bound:=fun x => ‖sch (v-1) (r/2) x‖)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro a ha
      rw [norm_neg,sch,sch,norm_mul,norm_mul,nlx,nlx]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt ha) (inv_pos.mpr hx).le))) (norm_nonneg _))
    (sch_int (v-1) (half_pos hr)).norm
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fun a _ => sch_der hx v a)
  simpa only [intK,integral_neg] using! he.2

end Spec

end Estimate
end MX19
