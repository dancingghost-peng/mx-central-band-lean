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

abbrev Prime36 (n : ℕ) := {p : ℕ // p.Prime ∧ p ∣ n}
def rep36 (sf : Squarefree n) (p : Prime36 n) := (AL36.existsRep sf p.property.2).choose
theorem repSpec36 (sf : Squarefree n) (p : Prime36 n) : AL36 n p.val (rep36 sf p) :=
  (AL36.existsRep sf p.property.2).choose_spec

def actLin36 (d : q ≠ 0) (b : G33) (h : Bool) (k : ℕ) : Module.End ℂ (ℍ → ℂ) where
  toFun := act36 d b h k
  map_add' := by intro f j;funext z;simp [act36,Slash33,mul_add]
  map_smul' := by intro c f;funext z;simp [act36,Slash33];ring

def transform36 (sf : Squarefree n) (h : Bool) (k : ℕ) :
    Bad35 n → Module.End ℂ (ℍ → ℂ)
  | none => ⟨⟨fun f => f ∘ mirror36 h,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | some p => actLin36 (repSpec36 sf p).nz (rep36 sf p) h k

namespace transform36
variable (sf : Squarefree n)
theorem fresh (a : Regular33 R) (c : Reg36 R) (j : Bad35 n)
    (v : New33 (atLevel33 R) n h k F) :
    ∃ A, New33 (atLevel33 R) n h k A ∧ pull33 A = transform36 sf h k j (pull33 F) := by
  cases j with
  | none => exact mirrorNew36 a c sf v
  | some p => exact (repSpec36 sf p).fresh a sf p.property.1 v

theorem twice (j : Bad35 n) (v : Autom33 n h k f) :
    transform36 sf h k j (transform36 sf h k j f) = f := by
  cases j with
  | none => funext z;exact congrArg f (mirrorTwice36 h z)
  | some p => exact (repSpec36 sf p).twice v

theorem commute (i j : Bad35 n) (v : Autom33 n h k f) :
    transform36 sf h k i (transform36 sf h k j f) =
    transform36 sf h k j (transform36 sf h k i f) := by
  rcases i with _|p <;> rcases j with _|l
  · rfl
  · exact (repSpec36 sf l).mirror v
  · exact ((repSpec36 sf p).mirror v).symm
  by_cases e : l = p
  · subst l;rfl
  have cp := (Nat.coprime_primes l.property.1 p.property.1).mpr (fun he => e (Subtype.ext he))
  exact (repSpec36 sf l).comm (repSpec36 sf p)
    (cp.mul_dvd_of_dvd_of_dvd l.property.2 p.property.2) v

theorem total (j : Bad35 n) (v : Autom33 n h k f) :
    transform36 sf h k j (act36 sf.ne_zero ModularGroup.S h k f) =
    act36 sf.ne_zero ModularGroup.S h k (transform36 sf h k j f) := by
  cases j with
  | none => exact (AL36.full sf).mirror v
  | some p => exact (repSpec36 sf p).total sf v

theorem iso (a : Regular33 R) (j : Bad35 n)
    (v : F ∈ atLevel33 R n h k) (w : G ∈ atLevel33 R n h k)
    {A B : Field31} (e : pull33 A = transform36 sf h k j (pull33 F))
    (t : pull33 B = transform36 sf h k j (pull33 G)) :
    pet32 (μ33 n) F G = pet32 (μ33 n) A B := by
  cases j with
  | none => exact mirrorPet36 a sf v w e t
  | some p => exact actPet36 (repSpec36 sf p) a sf v w e t

theorem raised (a : Regular33 R) (j : Bad35 n)
    (hl : l.Prime) (cp : n.Coprime l)
    (v : F ∈ atLevel33 R n h k) (w : G ∈ atLevel33 R n h k)
    {A B : Field31} (e : pull33 A = transform36 sf h k j (pull33 F))
    (t : pull33 B = transform36 sf h k j (pull33 G)) :
    pet32 (μ33 (n*l)) (dilate31 l F) G = pet32 (μ33 (n*l)) (dilate31 l A) B := by
  have sp := (Nat.squarefree_mul cp).mpr ⟨sf,hl.squarefree⟩
  have f₁ := (cusp33 a).forms.go sp hl v
  have f₂ := (cusp33 a).forms.stay sp hl w
  cases j with
  | none => exact mirrorPet36 a sp f₁ f₂ (mirrorLift36 hl.ne_zero e) t
  | some p =>
    obtain ⟨b,u⟩ := AL36.existsRep sp (p.property.2.trans (dvd_mul_right n l))
    obtain ⟨d,hd,z⟩ := u.move p.property.2 hl.ne_zero
    apply actPet36 u a sp f₁ f₂
    · funext x
      rw [zoomval33 hl.ne_zero,e,z h k F x]
      exact congrFun (agree36 (repSpec36 sf p) hd v.2) _
    exact t.trans (agree36 (repSpec36 sf p) (u.lower p.property.2) w.2)
end transform36

end Spec

end Estimate
end MX19
