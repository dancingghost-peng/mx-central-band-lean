import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


def u37 (z w : ℍ) := cosh (dist w z) - 1
def r37 (s : ℝ) := arcosh (1+s)
def ball37 (z : ℍ) (s : ℝ) := {w | u37 z w < s}
def B37 (f : ℍ → ℝ) (z : ℍ) (s : ℝ) := ∫ w in ball37 z s, f w

theorem u37cont (z : ℍ) : Continuous (u37 z) := by unfold u37;fun_prop
theorem u37pos (z w : ℍ) : 0 ≤ u37 z w := sub_nonneg.mpr (Real.one_le_cosh _)
theorem r37pos {s : ℝ} (e : 0 < s) : 0 < r37 s :=
  arcosh_pos (by linarith)
theorem r37zero : Tendsto r37 (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun s : ℝ => 1+s) (𝓝[>] 0) (𝓝[≥] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((show Continuous (fun s : ℝ => 1+s) by fun_prop).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact show 1 ≤ 1 + s from le_add_of_nonneg_right (le_of_lt hs)
  have v : arcosh 1 = 0 := Real.arcosh_zero
  conv_rhs => rw [← v]
  exact (continuousOn_arcosh 1 (by simp)).tendsto.comp t

theorem ball37eq (z : ℍ) {s : ℝ} (e : 0 < s) :
    ball37 z s = Metric.ball z (r37 s) := by
  ext w
  rw [Metric.mem_ball,← cosh_strictMonoOn.lt_iff_lt (show dist w z ∈ Ici (0:ℝ) from dist_nonneg)
    (show r37 s ∈ Ici (0:ℝ) from (r37pos e).le),r37,cosh_arcosh (by linarith)]
  change cosh _ - 1 < s ↔ _
  constructor <;> intro h <;> linarith

theorem level37 (z : ℍ) {s : ℝ} (_e : 0 < s) : ∀ᵐ w : ℍ, u37 z w ≠ s := by
  have t : {w | u37 z w = s} ⊆ Metric.sphere z (r37 s) := by
    intro w hw
    rw [Metric.mem_sphere,r37,← arcosh_cosh (dist_nonneg (x:=w) (y:=z))]
    congr 1
    change cosh (dist w z)-1 = s at hw
    linarith
  have i : volume (Metric.sphere z (r37 s)) = 0 := by
    rw [UpperHalfPlane.volume_eq_lintegral,UpperHalfPlane.image_coe_sphere,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume _ _)]
    simp
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using measure_mono_null t i

theorem integral37 (g : ℂ → ℝ) (s : Set ℍ) :
    (∫ w in s, g (w:ℂ) ∂volume) =
    ∫ w in ((↑) : ℍ → ℂ) '' s, g w / w.im^2 ∂volume := by
  have a : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have b : Measurable (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2)) := by
    have m : Continuous (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
      UpperHalfPlane.continuous_im.subtype_mk _
    exact ((measurable_const.div m.measurable).pow_const _)
  rw [UpperHalfPlane.volume_def,restrict_withDensity' s,integral_withDensity_eq_integral_smul b,
    ← Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
    ← Measure.restrict_restrict',a.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe]
  · apply integral_congr_ae
    filter_upwards with z
    rw [NNReal.smul_def,smul_eq_mul]
    simp [div_eq_mul_inv,mul_comm]
  · exact UpperHalfPlane.measurableEmbedding_coe.measurableSet_range

end Spec
end Estimate
end MX19
