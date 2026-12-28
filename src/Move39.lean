import Signal39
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

def heckeLin39 (p : ℕ) [Fact p.Prime] : Module.End ℂ (ℍ → ℂ) where
  toFun f z := f (zoom33 (Fact.out (p:=p.Prime)).ne_zero z) + ∑ j, f (lower33 p j z)
  map_add' := by
    intro f g
    funext z
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sum]

theorem heckeVal39 [Fact p.Prime] (F : Field31) :
    heckeLin39 p (pull33 F) = action33 p F := by
  funext z
  rw [action33,zoomval33 (Fact.out (p:=p.Prime)).ne_zero]
  rfl

namespace Decomp39
variable (D : Decomp39)

theorem liftUp (sf : Squarefree (n*p)) (hp : p.Prime) (h : Bool) (i : ℕ) (b : Bool)
    (x : Vec34 (D.B n h i).d) :
    ∃ y, ∀ z, pull33 ((D.B (n*p) h i).φ y) z =
      pull33 (dilate31 (next33 b p) ((D.B n h i).φ x)) z := by
  have v := (cusp33 regular38).up sf hp ((D.B n h i).mem x) b
  refine ⟨_,congrFun (D.project sf v ?_)⟩
  intro e
  subst h
  have nz : next33 b p ≠ 0 := by cases b; exact one_ne_zero; exact hp.ne_zero
  obtain a|⟨a,r⟩ := D.nativeSignal (left33 sf) false i x rfl
  · left;funext z;rw [zoomval33 nz,a];rfl
  exact Or.inr ⟨a,r.dil nz⟩

theorem moveH (sf : Squarefree n) [Fact p.Prime] (cp : Nat.Coprime n p) (h : Bool) (i : ℕ)
    (x : Vec34 (D.B n h i).d) :
    ∃ y, (D.B n h i).view y = heckeLin39 p ((D.B n h i).view x) := by
  have hm := (D.B n h i).mem x
  obtain ⟨Y,v,r⟩ := heckeClosure34 (cusp33 regular38) sf cp hm
  have w : pull33 Y = heckeLin39 p ((D.B n h i).view x) :=
    (funext r).trans (heckeVal39 _).symm
  refine ⟨_,(D.project sf v ?_).trans w⟩
  intro e
  subst h
  obtain a|⟨a,u⟩ := D.nativeSignal sf false i x rfl
  · left
    change (D.B n false i).view x = 0 at a
    rw [w,a,map_zero]
  rw [funext r]
  have t := (Nat.squarefree_mul cp).mpr ⟨sf,(Fact.out (p:=p.Prime)).squarefree⟩
  exact Or.inr ⟨a,u.hecke t hm⟩

theorem moveW (sf : Squarefree n) (h : Bool) (i : ℕ) (x : Vec34 (D.B n h i).d) :
    ∃ y, (D.B n h i).view y =
      actLin36 sf.ne_zero ModularGroup.S h (key39 h i) ((D.B n h i).view x) := by
  obtain ⟨Y,v,r⟩ := (AL36.full sf).member regular38 ((D.B n h i).mem x)
  refine ⟨_,(D.project sf v ?_).trans r⟩
  intro e
  subst h
  rw [r]
  obtain a|⟨a,u⟩ := D.nativeSignal sf false i x rfl
  · left;rw [a];exact map_zero (actLin36 sf.ne_zero ModularGroup.S false (key39 false i))
  exact Or.inr ⟨a,u.full _ _⟩
end Decomp39

end Spec
end Estimate
end MX19
