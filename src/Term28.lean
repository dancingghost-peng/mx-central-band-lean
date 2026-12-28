import Coeff28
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

def jtL (ν : ℂ) (b : ℝ) (n : ℕ) (x : ℝ) := jConst ν n * lk (jOrder ν n) b x
theorem jt_mass {ν : ℂ} (hν : ν.re = 0) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), ‖jtL ν b n x‖) ≤
    ((1/b)/‖Complex.Gamma (1+ν)‖)*((1/b)^n/(n.factorial:ℝ)) := by
  have hf := (show (0:ℝ) < n.factorial from by exact_mod_cast n.factorial_pos)
  have hg := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (s:=1+ν) (by simp [hν]))
  have hj := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (jo_pos hν n))
  simp only [jtL,norm_mul]
  rw [integral_const_mul,lk_mass (jo_pos hν n) hb,jo_re hν,Real.Gamma_nat_eq_factorial,
    Real.rpow_add (by positivity)]
  rw [Real.rpow_natCast,Real.rpow_one,jConst,norm_div,norm_pow,norm_neg,norm_one,
    one_pow,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (by positivity : 0 < (n.factorial:ℝ)*(n.factorial * ‖Complex.Gamma (1+ν)‖))
    (mul_le_mul_of_nonneg_left (jo_lower hν n) hf.le)) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem jt_value {ν : ℂ} (hν : ν.re = 0) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), jtL ν b n x) =
    pl b (-1-ν) * ((-↑(b⁻¹:ℝ):ℂ)^n / (n.factorial:ℂ)) := by
  have e : pl b (-jOrder ν n) = pl b (-1-ν) * ((↑(b⁻¹:ℝ)):ℂ)^n := by
    rw [Complex.ofReal_inv,inv_pow,← pl_nat hb,← pl_neg,pl_mul]
    unfold jOrder;congr 1;ring
  have hj := Complex.Gamma_ne_zero_of_re_pos (jo_pos hν n)
  unfold jtL
  rw [integral_const_mul,lk_value (jo_pos hν n) hb,e,jConst,neg_eq_neg_one_mul (↑(b⁻¹:ℝ):ℂ),mul_pow]
  field_simp

end Spec

end Estimate
end MX19
