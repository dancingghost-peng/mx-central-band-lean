import Quad28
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

theorem pl_sqY (y : ℝ) (v : ℂ) :
    pl (sqY y) v = pl (2*π*y) (2*v) := by
  rw [pl,pl,sqY,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  push_cast;congr 1;ring
theorem jScaled_eq {y : ℝ} (hy : 0 < y) (ν : ℂ) :
    jScaled ν (sqY y) = besselJ ν (4*π*y) * pl (2*π*y) ν := by
  have e : ((↑(4*π*y:ℝ)):ℂ)/2 = ↑(2*π*y:ℝ) := by push_cast;ring
  have hp : 0 < 2*π*y := by positivity
  have hq : 0 < sqY y := by unfold sqY;positivity
  rw [jScaled,besselJ,e,← pl_pow hp,← tsum_mul_left,← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [jTerm,e,jConst,show jOrder ν n-1 = (n:ℂ)+ν by unfold jOrder;ring,
    ← pl_mul,pl_nat hq,pl_sqY, two_mul ν,← pl_mul,sqY,Complex.ofReal_pow,
    neg_eq_neg_one_mul ((↑(2*π*y:ℝ):ℂ)^2),mul_pow,jOrder]
  ring

def jWeight (T u : ℝ) : ℂ := Complex.I/π * baseW T u
def jA (s : ℂ) (u : ℝ) := s/2+Complex.I*u
def jB (s : ℂ) (u : ℝ) := 1-s/2+Complex.I*u
theorem j_dy (T u : ℝ) (s : ℂ) (y : ℝ) (hy : 0 < y) :
    (dyY y:ℂ) * (jWeight T u * jScaled (orderP u) (sqY y) * pl (sqY y) (-jB s u)) =
    (2 * pl (2*π) s) * densityM (fun w => piece T w u) s y := by
  have hp : 0 < 2*π*y := by positivity
  have e : pl (2*π*y) (s-2) = (pl (2*π) s * pl y s) / (↑(2*π*y:ℝ):ℂ)^2 := by
    rw [sub_eq_add_neg,← pl_mul,pl_neg,show (2:ℂ) = ↑(2:ℕ) by norm_num,pl_nat hp,
      div_eq_mul_inv]
    have z : pl (2*π*y) s = pl (2*π) s * pl y s := by
      rw [pl,pl,pl,← Complex.exp_add,Real.log_mul (by positivity) hy.ne',
        Complex.ofReal_add,mul_add]
    rw [z]
  rw [jScaled_eq hy,pl_sqY,← mul_assoc (jWeight T u),mul_assoc (jWeight T u * _),pl_mul,
    show orderP u+2*(-jB s u) = s-2 by unfold orderP jB;ring,e,
    densityM,piece,evalJ hy (by simp)]
  change _ = (2*pl (2*π) s)*(_ * pl y s / (y:ℂ))
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold dyY jWeight orderP
  push_cast;field_simp

end Spec

end Estimate
end MX19
