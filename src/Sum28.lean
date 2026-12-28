import Term28
import Recip28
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

theorem lap_bessel {ν : ℂ} (hν : ν.re = 0) (α : ℂ) (b : ℝ) (hb : 0 < b) :
    (∫ x in Set.Ioi (0:ℝ), α * jScaled ν x * lx b x) =
    α * pl b (-1-ν) * lx 1 b⁻¹ := by
  have hi (n : ℕ) : IntegrableOn (jtL ν b n) (Set.Ioi 0) :=
    (lk_integral (jo_pos hν n) hb).const_mul (jConst ν n)
  have hsum := Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
    (jt_mass hν hb) ((Real.summable_pow_div_factorial (1/b)).mul_left ((1/b)/‖Complex.Gamma (1+ν)‖))
  have eq (x : ℝ) : α * jScaled ν x * lx b x = α * ∑' n, jtL ν b n x := by
    rw [mul_assoc,jScaled,← tsum_mul_right]
    simp only [jtL,lk,mul_assoc]
  simp_rw [eq]
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [jt_value hν hb]
  rw [tsum_mul_left,← mul_assoc,lx,Complex.ofReal_one,one_mul,Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_div]

end Spec

end Estimate
end MX19
