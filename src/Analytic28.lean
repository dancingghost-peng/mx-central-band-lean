import Original27
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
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
theorem holo_integral {μ : Measure ℝ} (F : ℂ → ℝ → ℂ) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hm : ∀ w, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ u ∂μ, ∀ w ∈ ball z (2*r), DifferentiableAt ℂ (fun s => F s u) w)
    {B : ℝ → ℝ} (hi : Integrable B μ)
    (hb : ∀ᵐ u ∂μ, ∀ w ∈ ball z (2*r), ‖F w u‖ ≤ B u) :
    DifferentiableAt ℂ (fun s => ∫ u, F s u ∂μ) z := by
  let D := fun s u => deriv (fun w => F w u) s
  have hz : z ∈ ball z (2*r) := mem_ball_self (by positivity)
  have ha : AEStronglyMeasurable (D z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f:=fun t u => t⁻¹ • (F (z+t) u - F z u))
      (fun t => ((hm (z+t)).sub (hm z)).const_smul t⁻¹)
    filter_upwards [hd] with u hu
    exact (hu z hz).hasDerivAt.tendsto_slope_zero
  have e {w : ℂ} (hw : w ∈ ball z r) : closedBall w r ⊆ ball z (2*r) := by
    intro x hx
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x w z]
  have hI : Integrable (F z) μ := hi.mono' (hm _) (hb.mono fun _ h => h _ hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    (Eventually.of_forall hm) hI (F':=D) ha ?_ (hi.div_const r) ?_).2.differentiableAt
  · filter_upwards [hd,hb] with u hu bu
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      intro v hv
      exact (hu v (e hw (closure_ball_subset_closedBall hv))).differentiableWithinAt
    · exact fun v hv => bu v (e hw (sphere_subset_closedBall hv))
  · filter_upwards [hd] with u hu
    exact fun w hw => (hu w (e hw (mem_closedBall_self hr.le))).hasDerivAt

theorem gamma_diff {z : ℂ} (h : 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n e
  rw [e,Complex.neg_re,Complex.natCast_re] at h
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end Spec

end Estimate
end MX19
