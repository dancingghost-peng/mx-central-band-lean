import Area91
import Radius91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f g : ℍ → ℝ} {z : ℍ} {M : ℝ} {s : ℝ}

def bracket (f : ℍ → ℝ) (z : ℍ) (s : ℝ) := F s * deriv (B37 f z) s + k s * B37 f z s

theorem wronskian (r : Radial) (c : Continuous f) (u : Continuous g) (h : moment f g z)
    (e : 0<s) : HasDerivAt (bracket f z) (-(D s*B37 f z s + D s*B37 g z s)) s := by
  convert! ((r.ode s e).mul (inhomogeneous c u h e)).add
    ((d_k r e).mul (MX91.diff c u h e).hasDerivAt) using 1
  unfold F
  field_simp
  ring

theorem initial (r : Radial) (c : Continuous f) (u : Continuous g) (h : moment f g z) :
    Tendsto (bracket f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have v := (r.source.mul (slope c u h)).add (r.zero.mul (center37 c z))
  rw [show 1/(2*π)*(2*π*f z)+0*(2*π*f z)=f z by field_simp;ring] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  unfold bracket
  field_simp

theorem distant (r : Radial) (c : Continuous f) (b : ∀ w, |f w| ≤ M) (z : ℍ) :
    Tendsto (bracket f z) atTop (𝓝 0) := by
  have v := (r.far.norm.add r.far'.norm).mul_const (M*(2*π))
  rw [norm_zero,zero_add,zero_mul] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold bracket
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hs.le,add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (derivative_cost c b z hs) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (disk_cost c b z hs) (norm_nonneg _)).trans
    (le_of_eq (by ring))
end MX91
