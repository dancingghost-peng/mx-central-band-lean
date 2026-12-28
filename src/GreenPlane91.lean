import Source91
import PointSource91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


theorem decreasing : AntitoneOn k (Ioi 0) := by
  have h : DifferentiableOn ℝ k (Ioi 0) :=
    fun x hx => (derivative hx).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) h.continuousOn (h.mono interior_subset)
  intro x hx
  exact neg_nonneg.mp (D_pos (interior_subset hx))

theorem tail_control {s : ℝ} (e : 0<s) : s*k s ≤ 2*(F (s/2) - F s) := by
  have y := half_pos e
  have q := half_lt_self e
  obtain ⟨v,h,d⟩ := exists_hasDerivAt_eq_slope F (fun t => -k t) q
    (fun t ht => (ode (y.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => ode (y.trans ht.1))
  have i := decreasing (show v ∈ Ioi (0:ℝ) from y.trans h.1) e h.2.le
  rw [eq_div_iff (by linarith)] at d
  nlinarith [mul_le_mul_of_nonneg_left i e.le]

theorem vanish {l : Filter ℝ} {c : ℝ} (p : ∀ᶠ x in l, 0<x)
    (a : Tendsto (fun x => x/2) l l) (h : Tendsto F l (𝓝 c)) :
    Tendsto (fun s => s*k s) l (𝓝 0) := by
  have t := ((h.comp a).sub h).const_mul 2
  rw [sub_self,mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [p] with s hs
    exact mul_nonneg hs.le (profile_nonneg _)
  filter_upwards [p] with s hs
  exact tail_control hs

theorem radial : Radial where
  diff _ h := (derivative h).differentiableAt
  ode _ h := MX91.ode h
  pos _ h := D_pos h
  source := MX91.source
  far := MX91.far
  far' := vanish (eventually_gt_atTop _) half_top far
  zero := by
    apply vanish self_mem_nhdsWithin _ source
    apply tendsto_nhdsWithin_iff.mpr
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa using! h.div_const 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos ht

theorem plane : Point := point radial
end MX91
