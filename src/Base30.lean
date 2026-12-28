import Uniform29
import Mathlib.Analysis.Calculus.SmoothSeries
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
def JJ (v : ℂ) (y : ℝ) := besselJ v (4*π*y)
def KK (v : ℂ) (y : ℝ) := besselK v (4*π*y)
def ray (y : ℝ) := 2*π*y
def wave30 (y : ℝ) := (↑(4*π*y:ℝ) : ℂ)
theorem ray_pos {y : ℝ} (hy : 0 < y) : 0 < ray y := by unfold ray;positivity
theorem wav_eq (y : ℝ) : wave30 y = 2*(ray y:ℂ) := by unfold wave30 ray;push_cast;ring
theorem dpl {y : ℝ} (hy : 0 < y) (v : ℂ) :
    HasDerivAt (fun t => pl (ray t) v) (pl (ray y) v * v / y) y := by
  have d : HasDerivAt ray (2*π) y := by
    simpa only [mul_one] using! (hasDerivAt_id' y).const_mul (2*π)
  have e := (((d.log (ray_pos hy).ne').ofReal_comp).const_mul v).cexp
  unfold pl
  convert! e using 1
  unfold ray;push_cast
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
theorem dray (y : ℝ) : HasDerivAt (fun t => (ray t:ℂ)) (↑(2*π:ℝ)) y := by
  simpa only [mul_one] using! ((hasDerivAt_id' y).const_mul (2*π)).ofReal_comp
theorem dsqY (y : ℝ) : HasDerivAt sqY (2*ray y*(2*π)) y := by
  simpa [ray,sqY] using! ((hasDerivAt_id' y).const_mul (2*π)).pow 2

theorem pmul {y : ℝ} (hy : 0 < y) (v : ℂ) :
    pl y (v+1) = pl y v * (y:ℂ) := by rw [← pl_mul,pl_one hy]

def scaleR {σ e : ℂ} {f : ℝ → ℂ} (b : Radial σ e f) (c : ℂ) :
    Radial σ e (fun y => c*f y) where
  δ y := c*b.δ y
  first y h := by simpa only [← mul_div_assoc] using! (b.first y h).const_mul c
  second y h := by
    convert! (b.second y h).const_mul c using 1
    ring

def subR {σ e : ℂ} {f g : ℝ → ℂ} (a : Radial σ e f) (b : Radial σ e g) :
    Radial σ e (fun y => f y-g y) where
  δ y := a.δ y-b.δ y
  first y h := by simpa only [sub_div] using! (a.first y h).sub (b.first y h)
  second y h := by simpa only [mul_sub,sub_div] using! (a.second y h).sub (b.second y h)

end Spec

end Estimate
end MX19
