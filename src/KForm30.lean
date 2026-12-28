import SchFold30
import SchDer30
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

theorem intK_eq (v : ℂ) {y : ℝ} (hy : 0 < y) :
    intK v (sqY y) = (2 * pl (ray y) v) * KK v y := by
  obtain ⟨hi,e⟩ := sch_sub (ray_pos hy) v
  change intK v ((ray y)^2) = _
  rw [← e,← intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) hi.integrableOn hi.integrableOn,
    ← show (∫ x in Set.Ioi (0:ℝ), shv v (ray y) (-x)) = ∫ x in Set.Iic (0:ℝ), shv v (ray y) x by rw [integral_comp_neg_Ioi,neg_zero],
    ← integral_add hi.comp_neg.integrableOn hi.integrableOn,KK,besselK,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [shv_eq (ray_pos hy),shv_eq (ray_pos hy),Real.cosh_neg,Complex.ofReal_neg,
    mul_neg,Complex.cosh,show -(2*ray y) = -(4*π*y) by unfold ray;ring]
  ring

theorem kk_eq (v : ℂ) {y : ℝ} (hy : 0 < y) :
    KK v y = (1/2)*pl (ray y) (-v)*intK v (sqY y) := by
  rw [intK_eq v hy,pl_neg]
  have hn := pl_ne (ray y) v
  field_simp

theorem kk_even (v : ℂ) : KK (-v) = KK v := by
  funext y;simp [KK,besselK,neg_mul,Complex.cosh_neg]

end Spec

end Estimate
end MX19
