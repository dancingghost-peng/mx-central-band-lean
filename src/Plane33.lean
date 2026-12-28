import Domain33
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
def xy33 (z : ℍ) : Domain32 := (z.re,z.im)
theorem embed33 : MeasurableEmbedding xy33 :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

theorem density33 (S : Set ℍ) :
    volume S = ∫⁻ z in xy33 '' S, ENNReal.ofReal (1 / z.2^2) := by
  have a := Complex.volume_preserving_equiv_real_prod
  let f : Domain32 → ENNReal := fun z => ENNReal.ofReal (1/z.2^2)
  rw [UpperHalfPlane.volume_eq_lintegral]
  change _ = ∫⁻ z in (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' S, f z
  rw [Set.image_comp,← (a.restrict_image_emb Complex.measurableEquivRealProd.measurableEmbedding
    (UpperHalfPlane.coe '' S)).lintegral_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards with z
  change _ = ENNReal.ofReal (1 / z.im^2)
  by_cases e : z.im = 0
  · simp [e]
  rw [show 1 / z.im^2 = (|z.im|^2)⁻¹ by rw [sq_abs,one_div],
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
  simp [← Real.norm_eq_abs, inv_pow]
  rw [ENNReal.coe_inv (pow_ne_zero _ (nnnorm_ne_zero_iff.mpr e)), ENNReal.coe_pow]
  rfl

theorem transport33 (D : Set ℍ) :
    MeasurePreserving xy33 (volume.restrict D) (hyp32 (xy33 '' D)) := by
  refine ⟨embed33.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply embed33.measurable hs,Measure.restrict_apply (embed33.measurable hs),
    density33,hyp32,withDensity_apply _ hs,Measure.restrict_restrict hs]
  congr 2
  ext x
  simp only [Set.mem_image,Set.mem_inter_iff,Set.mem_preimage]
  grind

def pull33 (F : Field31) (z : ℍ) := F z.re z.im
def dot33 (F G : Field31) (z : ℍ) := pull33 F z * star (pull33 G z)
theorem pet33 (D : Set ℍ) (F G : Field31) :
    pet32 (hyp32 (xy33 '' D)) F G = ∫ z in D, dot33 F G z :=
  ((transport33 D).integral_comp embed33 (integrand32 F G)).symm

theorem int33 (D : Set ℍ) (F G : Field31) :
    Integrable (integrand32 F G) (hyp32 (xy33 '' D)) ↔ IntegrableOn (dot33 F G) D := by
  rw [← (transport33 D).map_eq]
  exact embed33.integrable_map_iff
end Spec

end Estimate
end MX19
