import JDiff30
import DerInt30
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
open Metric
def dj (v : ℂ) (y : ℝ) := deriv (fun w => JJ w y) v

theorem near_zero30 {v : ℂ} (h : v ∈ closedBall (0:ℂ) (2*(1/16))) : |v.re| ≤ 1/8 := by
  rw [mem_closedBall,dist_zero_right] at h
  exact (Complex.abs_re_le_norm v).trans (by linarith)

theorem dj_mell {s : ℂ} (ha : 7/32 < s.re) (hu : s.re < 1/2) :
    IntegrableOn (densityM (dj 0) s) (Set.Ioi 0) ∧
    HasDerivAt (fun v => momentM (JJ v) s) (momentM (dj 0) s) 0 := by
  have hd : -1/2 < (-(1/8):ℝ) := by norm_num
  obtain ⟨C,h⟩ := j_major (isCompact_closedBall (0:ℂ) (2*(1/16))) hd
    (fun v hv => (abs_le.mp (near_zero30 hv)).1) s
  have hi := (env_int (d:=-(1/8)) (by linarith) hu).const_mul C
  have e := holo_der30 (μ:=volume.restrict (Set.Ioi 0)) (fun v => densityM (JJ v) s)
    (z:=0) (r:=1/16) (by norm_num) (fun v => j_meas v s)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      intro w hw
      have hw' := hd.trans_le (abs_le.mp (near_zero30 (ball_subset_closedBall hw))).1
      exact ((j_order hw' hy).mul_const _).div_const _)
    hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact fun w hw => h w (ball_subset_closedBall hw) y hy)

  have ed : (fun y => deriv (fun v => densityM (JJ v) s y) 0) =ᵐ[volume.restrict (Set.Ioi 0)]
      densityM (dj 0) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact ((((j_order (v:=0) (by norm_num) hy).hasDerivAt).mul_const
      (Complex.exp (s*↑(Real.log y)))).div_const (y:ℂ)).deriv
  refine ⟨e.1.congr ed,?_⟩
  rw [integral_congr_ae ed] at e
  exact e.2

end Spec

end Estimate
end MX19
