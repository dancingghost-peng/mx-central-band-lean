import Curve27
import Move27
import Mellin27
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
/-- Inputs on the original positive strip. No value on Re s = -7. -/
structure PositiveBK (T : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (logKernel T)
  small : BesselMove T
  holo : DifferentiableOn ℂ (mell T) {s | s.re ∈ Set.Ioo (-10) 102}
  absolute : Integrable (logM T (1/4))
  positive : ∀ s ∈ bandM 0 (1/4), mell T s = ∫ y in Set.Ioi (0:ℝ), physical T s y

theorem PositiveBK.extend {G T : ℝ} (st : Stirling G) (ht : 1 ≤ T) (b : PositiveBK T) :
    Contours T := by
  refine ⟨b.smooth,(move_small b.small),b.holo,?_⟩
  have he := lower_edge st ht b.smooth (move_small b.small)
  have hl := analytic_log (a:=-15/2) (b:=1/4) b.smooth.continuous
    (by push_cast;exact he) (by push_cast;exact b.absolute)
  have hm : AnalyticOnNhd ℂ (fun s => 2*mell T s) (bandM (-15/2) (1/4)) := by
    apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
    apply DifferentiableOn.const_mul
    apply b.holo.mono
    intro z hz
    rcases hz with ⟨h1,h2⟩
    constructor <;> linarith
  have hz : (1/8:ℂ) ∈ bandM (-15/2) (1/4) := by norm_num [bandM]
  have heq : (fun s => 2*mell T s) =ᶠ[𝓝 (1/8:ℂ)] lM T := by
    filter_upwards [(band_open 0 (1/4)).mem_nhds (show (1/8:ℂ) ∈ bandM 0 (1/4)
      by norm_num [bandM])] with s hs
    rw [b.positive s hs]
    exact log_to_line _ _
  have h := hm.eqOn_of_preconnected_of_eventuallyEq hl (band_convex _ _).isPreconnected hz heq
  intro s hs
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  rw [log_to_line]
  exact h (show s ∈ bandM (-15/2) (1/4) by norm_num [bandM,hs])

def Positive65 := ∀ T : ℝ, 1 ≤ T → FirstKind T → PositiveBK T
theorem from_positive {G : ℝ} (st : Stirling G) (bk : Positive65) : BK65 :=
  fun T ht h => (bk T ht h).extend st ht

end Spec

end Estimate
end MX19
