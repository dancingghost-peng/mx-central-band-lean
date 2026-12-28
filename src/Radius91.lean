import Point91
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


def k (s : ℝ) : ℝ := profile (r37 s)
def D (s : ℝ) : ℝ := -deriv k s
def F (s : ℝ) : ℝ := s*(s+2)*D s

/-- Purely scalar checks for the explicit Euler integral. -/
structure Radial : Prop where
  diff : ∀ s : ℝ, 0<s → DifferentiableAt ℝ k s
  ode : ∀ s : ℝ, 0<s → HasDerivAt F (-k s) s
  pos : ∀ s : ℝ, 0<s → 0 ≤ D s
  source : Tendsto F (𝓝[>] 0) (𝓝 (1/(2*π)))
  zero : Tendsto (fun s => s*k s) (𝓝[>] 0) (𝓝 0)
  far : Tendsto F atTop (𝓝 0)
  far' : Tendsto (fun s => s*k s) atTop (𝓝 0)

variable {a b : ℝ} {u v : ℝ → ℝ}
def patch (u : ℝ → ℝ) (a t : ℝ) := if t=0 then a else u t
theorem at_zero (h : Tendsto u (𝓝[>] 0) (𝓝 a)) :
    ContinuousWithinAt (patch u a) (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  unfold ContinuousWithinAt
  rw [show patch u a 0 = a by simp [patch]]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [patch,if_neg (ne_of_gt ht)]

theorem patch_diff (a : ℝ) (d : ∀ s, 0<s → HasDerivAt u (v s) s) (s : ℝ) (e : s ∈ Ioi 0) :
    HasDerivAt (patch u a) (v s) s := by
  apply (d s e).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0<s from e)] with t ht
  rw [patch,if_neg (ne_of_gt ht)]

theorem patch_lim (a : ℝ) (h : Tendsto u atTop (𝓝 b)) : Tendsto (patch u a) atTop (𝓝 b) := by
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [patch,if_neg ht.ne']

theorem primitive (h : Tendsto u (𝓝[>] 0) (𝓝 a))
    (d : ∀ s, 0<s → HasDerivAt u (v s) s) (i : IntegrableOn v (Ioi 0)) (l : Tendsto u atTop (𝓝 b)) :
    ∫ s in Ioi (0:ℝ), v s = b-a := by
  simpa only [patch,if_pos] using
    integral_Ioi_of_hasDerivAt_of_tendsto (at_zero h) (patch_diff a d) i (patch_lim a l)

theorem d_k (r : Radial) {s : ℝ} (e : 0<s) : HasDerivAt k (-D s) s := by
  rw [D,neg_neg]
  exact (r.diff s e).hasDerivAt

theorem radial_weight (r : Radial) :
    IntegrableOn (fun s => s*D s) (Ioi 0) := by
  have d (s : ℝ) (e : 0<s) :
      HasDerivAt (fun t => -(F t + t*k t)) (s*D s) s := by
    convert! ((r.ode s e).add ((hasDerivAt_id' s).mul (d_k r e))).neg using 1
    ring
  exact integrableOn_Ioi_deriv_of_nonneg (at_zero (r.source.add r.zero).neg)
    (patch_diff _ d) (fun s hs => mul_nonneg (le_of_lt hs) (r.pos s hs))
    (patch_lim _ (r.far.add r.far').neg)

theorem d_meas : Measurable D := (measurable_deriv k).neg

theorem ray (r : Radial) {a : ℝ} (e : 0<a) : ∫ s in Ioi a, D s = k a := by
  have t : Tendsto k atTop (𝓝 0) := by
    have j := r.far'.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
    rw [zero_mul] at j
    apply j.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    field_simp
  have d (s : ℝ) (hs : s ∈ Ici a) : HasDerivAt (fun t => -k t) (D s) s := by
    simpa only [neg_neg] using! (d_k r (e.trans_le hs)).neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg (g' := D) (a:=a) (d a self_mem_Ici).continuousAt.continuousWithinAt
    (fun s hs => d s (show a≤s from le_of_lt hs)) (fun s hs => r.pos s (e.trans hs)) t.neg
end MX91
