import PS30
import Ladder30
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
theorem j_form (v : ℂ) {y : ℝ} (hy : 0 < y) :
    JJ v y = pl (ray y) v * PS v (sqY y) := by
  rw [JJ,besselJ,show (↑(4*π*y:ℝ):ℂ)/2 = (ray y:ℂ) by unfold ray;push_cast;ring,
    ← pl_pow (ray_pos hy),PS]
  congr 1
  apply tsum_congr
  intro n
  rw [jTerm,jConst,jOrder,show (↑(4*π*y:ℝ):ℂ)/2 = (ray y:ℂ) by unfold ray;push_cast;ring,
    show sqY y=(ray y)^2 by rfl,Complex.ofReal_pow,neg_eq_neg_one_mul ((ray y:ℂ)^2),mul_pow]
  ring

theorem j_first {v : ℂ} (h : -1/2 ≤ v.re) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (JJ v) (step30 v (JJ v) (JJ (v+1)) y/y) y := by
  have e := (ps_der h (sqY y)).comp_ofReal.scomp y (dsqY y)
  have hx : JJ v =ᶠ[𝓝 y] (fun x => pl (ray x) v*PS v (sqY x)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hu;exact j_form v hu
  apply HasDerivAt.congr_of_eventuallyEq _ hx
  convert! (dpl hy v).mul e using 1
  rw [step30,j_form v hy,j_form (v+1) hy,pmul (ray_pos hy),wav_eq,Complex.real_smul]
  simp only [Function.comp_def]
  have hn := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold ray
  push_cast;field_simp;ring

theorem j_up {v : ℂ} (h : -1/2 ≤ v.re) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (JJ (v+1)) ((-(v+1)*JJ (v+1) y + 1*wave30 y*JJ v y)/y) y := by
  convert! j_first (up30 h) y hy using 1
  rw [step30,j_form v hy,j_form (v+1) hy,j_form (v+1+1) hy,pmul (ray_pos hy) (v+1),
    pmul (ray_pos hy) v,ps_rel h,wav_eq,show sqY y = (ray y)^2 by rfl,Complex.ofReal_pow]
  ring

def j_radial {v : ℂ} (h : -1/2 ≤ v.re) : Radial 1 (v^2) (JJ v) :=
  ladder30 (j_first h) (j_up h)

end Spec

end Estimate
end MX19
