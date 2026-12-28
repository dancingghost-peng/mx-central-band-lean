import Base30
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

theorem pl_der {y : ℝ} (hy : 0 < y) (v : ℂ) :
    HasDerivAt (fun t => pl t v) (pl y v * v / y) y := by
  have e := (((Real.hasDerivAt_log hy.ne').ofReal_comp).const_mul v).cexp
  unfold pl
  convert! e using 1
  push_cast;ring

variable {ev : ℂ} {f : ℝ → ℂ}
def liftU (f : ℝ → ℂ) (x : ℝ) := pl x (1/2)*f x
def liftV (b : Radial 1 ev f) (x : ℝ) := pl x (-1/2)*(b.δ x + f x/2)
def ek (ev : ℂ) (u : ℂ) (x : ℝ) := (ev-1/4)*u/(x:ℂ)^2

theorem lift1 (b : Radial 1 ev f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (liftU f) (liftV b y) y := by
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have e : pl y (1/2) = pl y (-1/2) * y := by rw [← pmul hy];norm_num
  convert! (pl_der hy (1/2)).mul (b.first y hy) using 1
  rw [liftV,e]
  field_simp;ring

theorem lift2 (b : Radial 1 ev f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (liftV b) (ek ev (liftU f y) y - (4*π)^2 • liftU f y) y := by
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  have e : pl y (1/2) = pl y (-1/2) * y := by rw [← pmul hy];norm_num
  convert! (pl_der hy (-1/2)).mul ((b.second y hy).add ((b.first y hy).div_const 2)) using 1
  rw [Complex.real_smul,ek,liftU,e,Pi.add_apply]
  push_cast;field_simp;ring

end Spec

end Estimate
end MX19
