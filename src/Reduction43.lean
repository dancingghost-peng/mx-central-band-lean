import Weak43
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
/-- The form domain above the closed cuspidal subspace. -/
structure Ambient43 {n : ℕ} (sf : Squarefree n) where
  W : Type
  [normed : NormedAddCommGroup W]
  [scalar : InnerProductSpace ℂ W]
  [complete : CompleteSpace W]
  J : W →L[ℂ] L43 n
  dense : DenseRange J
  degenerate : ∀ u : W, ‖u‖^2 ≤ ‖J u‖^2 → ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
    (J u : ℍ → ℂ) =ᵐ[area43 n] f → ∃ c : ℂ, ∀ z, f z = c
  elliptic : ∀ u : W, ∀ l : ℝ, weak43 J u l →
    ∃ f : ℍ → ℂ, (J u : ℍ → ℂ) =ᵐ[area43 n] f ∧ Autom33 n false 0 f ∧
      Continuous f ∧ PositiveDerivatives43 l (coord37 f Complex.re) ∧
      PositiveDerivatives43 l (coord37 f Complex.im)

attribute [instance] Ambient43.normed Ambient43.scalar Ambient43.complete

namespace Ambient43
variable {sf : Squarefree n} (A : Ambient43 sf)

def V := (cuspK43 sf).comap A.J.toLinearMap
theorem closed : IsClosed (A.V : Set A.W) := (cuspClosed43 sf).preimage A.J.continuous

instance completeV : CompleteSpace A.V := A.closed.completeSpace_coe

def j : A.V →L[ℂ] cuspK43 sf :=
  (A.J.comp A.V.subtypeL).codRestrict (cuspK43 sf) (fun x => x.property)

def Reduces : Prop := ∀ v : A.W,
  A.J (A.V.starProjection v) = (cuspK43 sf).starProjection (A.J v)

theorem denseCusp (r : A.Reduces) : DenseRange A.j := by
  intro x
  have b : (cuspK43 sf).orthogonalProjectionOnto x.val ∈ closure (Set.range A.j) := by
    refine A.dense.induction_on (p:=fun y => (cuspK43 sf).orthogonalProjectionOnto y ∈
      closure (Set.range A.j)) x.val (isClosed_closure.preimage
      (cuspK43 sf).orthogonalProjectionOnto.continuous) ?_
    intro y
    exact subset_closure ⟨A.V.orthogonalProjectionOnto y,Subtype.ext (r y)⟩
  simpa only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using b

theorem weakFull (r : A.Reduces) {u : A.V} {l : ℝ} (w : weak43 A.j u l) :
    weak43 A.J u.val l := by
  intro v
  have left := A.V.starProjection_inner_eq_zero v u.val u.property
  have right := (cuspK43 sf).starProjection_inner_eq_zero (A.J v) (A.J u.val) u.property
  rw [inner_sub_left,sub_eq_zero] at left right
  rw [left,right,← r]
  exact w (A.V.orthogonalProjectionOnto v)

end Ambient43

end Spec
end Estimate
end MX19
