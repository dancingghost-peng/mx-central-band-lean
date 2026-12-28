import JDom30
import JMom30
import Minus30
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

theorem j_absolute {s v : ℂ} (hv : -1/2 < v.re) (ha : 0 < ((s+v)/2).re)
    (hu : s.re < 1/2) : IntegrableOn (densityM (JJ v) s) (Set.Ioi 0) := by
  obtain ⟨C,h⟩ := j_major (S:={v}) isCompact_singleton hv (by simp) s
  have hh : 0 < s.re+v.re := by simp at ha;linarith
  apply ((env_int hh hu).const_mul C).mono' (j_meas v s)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact h v (by simp) y hy

theorem jm_eq {s v : ℂ} (hv : -1/2 < v.re) (ha : 0 < ((s+v)/2).re)
    (hu : s.re < 1/2) : momentM (JJ v) s = jm v s :=
  j_moment hv.le ha hu (j_absolute hv ha hu)

def hol30 (a : ℝ) (ha : 7/32 < a) (hu : a < 1/2) (k : ℕ) (hk : 2 ≤ k) :
    ClassicalKernel a 1 (((k:ℂ)-1)^2) (holKernel k) (holSymbol k) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hv : -1/2 < ((k:ℂ)-1).re := by simp;linarith
  rw [show holKernel k = fun y => 2*(π:ℂ)*Complex.I^k * JJ (k-1) y by rfl]
  refine ⟨scaleR (j_radial hv.le) _,?_,?_⟩
  · rw [dens_scale]
    exact (j_absolute (s:=(a:ℂ)) hv (by simp;linarith) hu).const_mul _
  · intro s hs
    rw [mom_scale,jm_eq hv (by simp;linarith) (by linarith),jm,holSymbol,
      show s+((k:ℂ)-1) = s+k-1 by ring,
      show 1-(s-((k:ℂ)-1))/2 = (1+k-s)/2 by ring]
    ring

end Spec

end Estimate
end MX19
