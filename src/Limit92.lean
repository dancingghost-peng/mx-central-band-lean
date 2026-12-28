import Unit92
import Layer92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open Metric
variable {p a : ℍ → ℝ}

theorem weakLimit (v : Lifted n a) (c : Continuous p) (k : HasCompactSupport p) :
    Tendsto (fun j => ∫ z, p z * avg j a z) atTop (𝓝 (∫ z, p z*a z)) := by
  have e (j : ℕ) : (∫ z, p z*avg j a z) = ∫ z, avg j p z*a z := by
    simp only [avg,←mul_div_assoc,div_mul_eq_mul_div,integral_div,act_symm _ v.localInt v.meas c k]
  simp_rw [e]
  let K := cthickening 1 (tsupport p)
  have h : IsCompact K := IsCompact.cthickening k
  obtain ⟨M,d⟩ := k.exists_bound_of_continuousOn c.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun z => max M 0 * ‖a z‖))
  · exact Eventually.of_forall fun j =>
      (((act_cont (bump j) c.locallyIntegrable).div_const _).measurable.mul v.meas).aestronglyMeasurable
  · filter_upwards [rad_small.eventually (gt_mem_nhds one_pos)] with j hj
    filter_upwards with z
    by_cases e : z ∈ K
    · rw [indicator_of_mem e,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply avg_bound
      intro w _
      by_cases u : w ∈ tsupport p
      · exact (d w u).trans (le_max_left _ _)
      rw [image_eq_zero_of_notMem_tsupport u,norm_zero]
      exact le_max_right _ _
    rw [indicator_of_notMem e,avg,act_vanish _ _ (le_of_lt hj) e]
    simp
  · exact (integrable_indicator_iff h.measurableSet).mpr
      ((v.localInt.integrableOn_isCompact h).norm.const_mul _)
  · exact Eventually.of_forall fun z => (normalized c z).mul_const _

theorem pair_int (v : LocallyIntegrable a volume) (c : Continuous p) (k : HasCompactSupport p) :
    Integrable (fun z => p z*a z) :=
  ((v.continuous_mul c).integrableOn_isCompact k).integrable_of_forall_notMem_eq_zero
    fun _ h => by rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

theorem determined {q : ℍ → ℝ} (v : LocallyIntegrable a volume)
    (u : LocallyIntegrable q volume)
    (h : ∀ p : ℍ → ℝ, Continuous p → HasCompactSupport p →
      (∫ z, p z * a z) = ∫ z, p z * q z) : a =ᵐ[volume] q := by
  have t : ∀ᵐ z, (a-q) z = 0 := by
    apply detect (v.sub u)
    intro f c k
    simp only [Pi.sub_apply,mul_sub]
    change (∫ z, onH37 f z*a z-onH37 f z*q z) = 0
    rw [integral_sub (pair_int v c.cont k) (pair_int u c.cont k),h _ c.cont k,sub_self]
  exact t.mono fun _ e => sub_eq_zero.mp e
end MX92
