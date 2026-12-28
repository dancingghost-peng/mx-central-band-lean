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


theorem nolevel (z : ℍ) {s : ℝ} : ∀ᵐ w : ℍ, u37 z w ≠ s := by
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


def layer (z : ℍ) (f : ℍ → ℝ) (s : ℝ) (w : ℍ) :=
  (ball37 z s).indicator (fun v => D s * f v) w

variable {f : ℍ → ℝ} {M : ℝ}

theorem layer_in (z : ℍ) (f : ℍ → ℝ) (s : ℝ) :
    ∫ w, layer z f s w = D s * B37 f z s := by
  unfold layer B37
  rw [integral_indicator (ball37meas z s),integral_const_mul]

theorem layer_out (r : Radial) (z : ℍ) (f : ℍ → ℝ) :
    ∀ᵐ w, (∫ s in Ioi (0:ℝ), layer z f s w) = kernel z w * f w := by
  filter_upwards [nolevel z (s:=0)] with w hw
  have e := lt_of_le_of_ne (u37pos z w) hw.symm
  have h : (fun s => layer z f s w) = (Ioi (u37 z w)).indicator (fun s => D s*f w) := by
    funext s
    by_cases v : u37 z w < s <;> simp [layer,indicator,ball37,v]
  rw [h, setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi e.le),
    integral_mul_const,ray r e]
  have t : 1+u37 z w = cosh (dist z w) := by rw [u37,dist_comm w z];ring
  rw [k,r37,t,arcosh_cosh dist_nonneg,kernel]

theorem layer_prod (r : Radial) (z : ℍ) (c : Continuous f) (b : ∀ w, |f w|≤M) :
    Integrable (Function.uncurry (layer z f))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℍ)) := by
  have m : Measurable (Function.uncurry (layer z f)) :=
    ((d_meas.comp measurable_fst).mul (c.measurable.comp measurable_snd)).indicator
      (measurableSet_lt ((u37cont z).measurable.comp measurable_snd) measurable_fst)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (integrable_indicator_iff (ball37meas z s)).mpr ((ball37int c z hs).const_mul (D s))
  apply (((radial_weight r).const_mul (M*(2*π)))).mono'
    m.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖∫ w, ‖layer z f s w‖‖ ≤ M*(2*π)*(s*D s)
  have i (w : ℍ) : ‖layer z f s w‖ = layer z (fun v => |f v|) s w := by
    by_cases a : w ∈ ball37 z s <;> simp [layer,a,norm_mul,abs_of_nonneg (r.pos s hs)]
  simp_rw [i]
  rw [layer_in,norm_mul,Real.norm_of_nonneg (r.pos s hs)]
  have q := disk_cost c.abs (fun w => (abs_abs _).le.trans (b w)) z hs
  exact (mul_le_mul_of_nonneg_left q (r.pos s hs)).trans (le_of_eq (by ring))

theorem layer_int (r : Radial) (z : ℍ) (c : Continuous f) (b : ∀ w, |f w|≤M) :
    IntegrableOn (fun s => D s * B37 f z s) (Ioi 0) := by
  simpa only [Function.uncurry,layer_in,IntegrableOn] using! (layer_prod r z c b).integral_prod_left

theorem layer_plane (r : Radial) (z : ℍ) (c : Continuous f) (b : ∀ w, |f w|≤M) :
    Integrable (fun w => kernel z w * f w) :=
  (layer_prod r z c b).integral_prod_right.congr (layer_out r z f)

theorem slices (r : Radial) (z : ℍ) (c : Continuous f) (b : ∀ w, |f w|≤M) :
    (∫ w, kernel z w * f w) = ∫ s in Ioi (0:ℝ), D s * B37 f z s := by
  rw [← integral_congr_ae (layer_out r z f),← integral_integral_swap (layer_prod r z c b)]
  simp_rw [layer_in]
end MX91
