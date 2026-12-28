import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Reflection36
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
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

abbrev planeSq36 := (volume : Measure ℍ).prod (volume : Measure ℍ)

theorem mpSq36 (b : eff33 n) : MeasurePreserving (fun z : ℍ × ℍ => b • z) planeSq36 planeSq36 :=
  (mp_eff33 b).prod (mp_eff33 b)

instance msSq36 (n : ℕ) : MeasurableConstSMul (eff33 n) (ℍ × ℍ) :=
  ⟨fun b => (mpSq36 b).measurable⟩
instance invSq36 (n : ℕ) : SMulInvariantMeasure (eff33 n) (ℍ × ℍ) planeSq36 :=
  ⟨fun b _ e => (mpSq36 b).measure_preimage e.nullMeasurableSet⟩

theorem diagFD36 (sf : Squarefree n) (T : ℍ × ℍ → ℍ)
    (m : Measure.QuasiMeasurePreserving T planeSq36 volume)
    (e : ∀ (b : eff33 n) z, T (b • z) = b • T z) :
    IsFundamentalDomain (eff33 n) (T ⁻¹' region33 n) planeSq36 := by
  apply IsFundamentalDomain.mk'' (((actual33 sf).meas.preimage m.measurable).nullMeasurableSet)
    _ _ (fun b => (mpSq36 b).quasiMeasurePreserving)
  · filter_upwards [m.ae (actual33 sf).cover] with z hz
    obtain ⟨g,hg,h⟩ := hz
    refine ⟨⟨_,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    rw [Set.mem_preimage,e];exact h
  intro b ne
  have d : Disjoint (b • (T ⁻¹' region33 n)) (T ⁻¹' region33 n) := by
    rw [← Set.image_smul]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hv
    change T (b • z) ∈ region33 n at hv
    obtain ⟨g,hg,t⟩ := repr33 b
    rw [e,t] at hv
    apply ne
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change b • w = w
    rw [t]
    rcases (actual33 sf).unique g hg _ hz hv with rfl|rfl
    · exact one_smul G33 w
    rw [SL_neg_smul,one_smul]
  exact d.aedisjoint

theorem fdLeft36 (sf : Squarefree n) :
    IsFundamentalDomain (eff33 n) (region33 n ×ˢ (Set.univ : Set ℍ)) planeSq36 := by
  rw [show region33 n ×ˢ (Set.univ : Set ℍ) = Prod.fst ⁻¹' region33 n by ext;simp]
  exact diagFD36 sf _ Measure.quasiMeasurePreserving_fst (fun _ _ => rfl)

theorem fdRight36 (sf : Squarefree n) :
    IsFundamentalDomain (eff33 n) ((Set.univ : Set ℍ) ×ˢ region33 n) planeSq36 := by
  rw [show (Set.univ : Set ℍ) ×ˢ region33 n = Prod.snd ⁻¹' region33 n by ext;simp]
  exact diagFD36 sf _ Measure.quasiMeasurePreserving_snd (fun _ _ => rfl)

theorem gIso36 (b : G33) : Isometry (fun z : ℍ => b • z) :=
  isometry_smul ℍ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) b)

theorem dd36 (b : eff33 n) (z w : ℍ) : dist (b • z) (b • w) = dist z w := by
  obtain ⟨g,_,t⟩ := repr33 b
  rw [t,t];exact (gIso36 g).dist_eq _ _

theorem ballArea36 (z w : ℍ) (t : ℝ) :
    volume.real (Metric.ball z t) = volume.real (Metric.ball w t) := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (SL(2,ℝ)) z w
  have v : MeasurePreserving (fun x : ℍ => g • x) :=
    measurePreserving_smul g.toGL volume
  rw [← hg,measureReal_def,measureReal_def,← (isometry_smul ℍ g).preimage_ball z t,
    v.measure_preimage measurableSet_ball.nullMeasurableSet]

end Spec

end Estimate
end MX19
