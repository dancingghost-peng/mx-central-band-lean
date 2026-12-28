import Mirror36
import Bad36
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

structure Reg36 (R : Ambient33) : Prop where
  cont : ∀ {h k} f, f ∈ R h k → Continuous f
  mirror : ∀ {h k f}, f ∈ R h k → f ∘ mirror36 h ∈ R h k

theorem mirrorMember36 (c : Reg36 R) (v : F ∈ atLevel33 R n h k) :
    ∃ A ∈ atLevel33 R n h k, pull33 A = pull33 F ∘ mirror36 h := by
  refine ⟨planeFn33 _,?_,back33 _⟩
  change pull33 _ ∈ R h k ∧ Autom33 n h k (pull33 _)
  rw [back33]
  exact ⟨c.mirror v.1,mirrorAuto36 v.2⟩

theorem mirrorPet36 (a : Regular33 R) (sf : Squarefree n)
    (v : F ∈ atLevel33 R n h k) (w : G ∈ atLevel33 R n h k)
    {A B : Field31} (e : pull33 A = pull33 F ∘ mirror36 h)
    (t : pull33 B = pull33 G ∘ mirror36 h) :
    pet32 (μ33 n) F G = pet32 (μ33 n) A B := by
  rw [μ33,Ω33,pet33,pet33,(mirrorGeom36 n h).integral sf ((cusp33 a).forms.st sf v w)]
  simp only [dot33,e,t,Function.comp_apply]

theorem mirrorLift36 (hp : p ≠ 0) (e : pull33 G = pull33 F ∘ mirror36 h) :
    pull33 (dilate31 p G) = pull33 (dilate31 p F) ∘ mirror36 h := by
  funext z
  rw [Function.comp_apply,zoomval33 hp,zoomval33 hp,e,Function.comp_apply,mirrorZoom36]

theorem mirrorNew36 (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n)
    (v : New33 (atLevel33 R) n h k F) :
    ∃ A, New33 (atLevel33 R) n h k A ∧ pull33 A = pull33 F ∘ mirror36 h := by
  obtain ⟨A,hA,t⟩ := mirrorMember36 c v.1
  refine ⟨A,⟨hA,?_⟩,t⟩
  intro m p hn hp b G w
  subst n
  obtain ⟨H,hH,e⟩ := mirrorMember36 c w
  have r : pull33 F = pull33 A ∘ mirror36 h := by
    funext z
    rw [Function.comp_apply,t,Function.comp_apply,mirrorTwice36]
  have z : next33 b p ≠ 0 := by cases b;exact one_ne_zero;exact hp.ne_zero
  rw [mirrorPet36 a sf ((cusp33 a).up sf hp w b) hA (mirrorLift36 z e) r]
  exact v.2 _ _ rfl hp b H hH

end Spec

end Estimate
end MX19
