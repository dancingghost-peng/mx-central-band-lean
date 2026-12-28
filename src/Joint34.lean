import Global33
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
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

theorem simultaneous34 {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : ι → Module.End ℂ E)
    (a : ∀ i, (T i).IsSymmetric) (b : Pairwise (Function.onFun Commute T)) :
    ∃ B : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E, ∃ L : Fin (finrank ℂ E) → ι → ℝ,
      ∀ j i, T i (B j) = (L j i:ℂ) • B j := by
  let A := fun (l : ι → ℂ) => ⨅ i, Module.End.eigenspace (T i) (l i)
  let C := {l // A l ≠ ⊥}
  let V := fun i : C => A i.val
  have ho : OrthogonalFamily ℂ (fun i => ↥(V i)) (fun i => (V i).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces a).comp
      (f:=fun i : C => i.val) Subtype.val_injective
  have ht : iSup V = ⊤ := by
    change (⨆ l : {l // A l ≠ ⊥}, A l.val) = ⊤
    rw [iSup_ne_bot_subtype A]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute a b
  have hi : DirectSum.IsInternal V := ho.isInternal_iff.mpr (by rw [ht];simp)
  let _ : Finite C := WellFoundedLT.finite_of_iSupIndep hi.submodule_iSupIndep
    (fun i => i.property)
  let _ : Fintype C := Fintype.ofFinite C
  let B := hi.subordinateOrthonormalBasis rfl ho
  let j' := fun j => hi.subordinateOrthonormalBasisIndex rfl j ho
  refine ⟨B,fun j i => ((j' j).val i).re,?_⟩
  intro j i
  have m : B j ∈ A (j' j).val := hi.subordinateOrthonormalBasis_subordinate rfl j ho
  have u := (Submodule.mem_iInf _).mp m i
  have e : Module.End.HasEigenvalue (T i) ((j' j).val i) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x:=B j) ⟨u,B.orthonormal.ne_zero j⟩
  rw [Complex.conj_eq_iff_re.mp ((a i).conj_eigenvalue_eq_self e)]
  exact Module.End.mem_eigenspace_iff.mp u

end Spec

end Estimate
end MX19
