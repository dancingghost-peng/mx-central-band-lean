import Coset33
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
theorem mp33 (g : G33) : MeasurePreserving (fun z : ℍ => g • z) :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume
theorem emb33 (g : G33) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  measurableEmbedding_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

def eff33 (N : ℕ) := (Gamma0 N).map (MulAction.toPermHom G33 ℍ)
theorem repr33 {N : ℕ} (g : eff33 N) :
    ∃ a ∈ Gamma0 N, ∀ z : ℍ, g • z = a • z := by
  obtain ⟨a,ha,e⟩ := Subgroup.mem_map.mp g.property
  exact ⟨a,ha,fun z => congrArg (fun b : Equiv.Perm ℍ => b z) e.symm⟩

theorem count33 : Countable G33 :=
  Function.Injective.countable (f:=fun (g : G33) (i j : Fin 2) => g i j)
    (by intro a b e;exact Subtype.ext e)

instance eff_count33 (N : ℕ) : Countable (eff33 N) := by
  let _ := count33
  exact Set.countable_coe_iff.mpr ((Set.to_countable (Gamma0 N : Set G33)).image _)

theorem mp_eff33 {N : ℕ} (a : eff33 N) : MeasurePreserving (fun z : ℍ => a • z) := by
  obtain ⟨g,_,e⟩ := repr33 a
  rw [funext e];exact mp33 g
instance eff_meas33 (N : ℕ) : MeasurableConstSMul (eff33 N) ℍ :=
  ⟨fun a => (mp_eff33 a).measurable⟩
instance eff_inv33 (N : ℕ) : SMulInvariantMeasure (eff33 N) ℍ volume :=
  ⟨fun a _ h => (mp_eff33 a).measure_preimage h.nullMeasurableSet⟩

structure FD33 (N : ℕ) (D : Set ℍ) : Prop where
  meas : MeasurableSet D
  cover : ∀ᵐ z : ℍ, ∃ g ∈ Gamma0 N, g • z ∈ D
  unique : ∀ g ∈ Gamma0 N, ∀ z ∈ D, g • z ∈ D → g = 1 ∨ g = -1

variable {N : ℕ} {D E : Set ℍ}
theorem FD33.domain (a : FD33 N D) : IsFundamentalDomain (eff33 N) D volume := by
  apply IsFundamentalDomain.mk'' a.meas.nullMeasurableSet _ _ (fun g => (mp_eff33 g).quasiMeasurePreserving)
  · filter_upwards [a.cover] with z hz
    obtain ⟨g,hg,h⟩ := hz
    exact ⟨⟨_,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩,h⟩
  · intro b hb
    obtain ⟨g,hg,he⟩ := repr33 b
    have d : Disjoint (b • D) D := by
      rw [← Set.image_smul]
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ hy
      change b • z ∈ D at hy
      rw [he] at hy
      apply hb
      apply Subtype.ext
      apply Equiv.ext
      intro w
      change b • w = w
      rw [he]
      rcases a.unique g hg z hz hy with rfl|rfl
      · exact one_smul G33 w
      · rw [SL_neg_smul,one_smul]
    exact d.aedisjoint

def Stable33 (N : ℕ) (F : ℍ → ℂ) := ∀ g ∈ Gamma0 N, ∀ z, F (g • z) = F z
theorem Stable33.eff {F : ℍ → ℂ} (h : Stable33 N F) (g : eff33 N) (z : ℍ) :
    F (g • z) = F z := by
  obtain ⟨a,ha,e⟩ := repr33 g
  rw [e];exact h _ ha _
theorem FD33.eq (a : FD33 N D) (b : FD33 N E) {F : ℍ → ℂ} (h : Stable33 N F) :
    ∫ z in D, F z = ∫ z in E, F z := a.domain.setIntegral_eq b.domain h.eff
end Spec

end Estimate
end MX19
