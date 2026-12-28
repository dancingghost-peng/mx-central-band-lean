import Move39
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

def Frame39.induce (P : Frame39 n h i) (T : Module.End ℂ (ℍ → ℂ))
    (e : ∀ x, ∃ y, P.view y = T (P.view x)) : Module.End ℂ (Vec34 P.d) where
  toFun x := (e x).choose
  map_add' := by
    intro x y
    apply P.inj
    rw [(e _).choose_spec,map_add,map_add,map_add,(e x).choose_spec,(e y).choose_spec]
  map_smul' := by
    intro r x
    apply P.inj
    rw [RingHom.id_apply,(e _).choose_spec,map_smul,map_smul,map_smul,(e _).choose_spec]

theorem Frame39.induced (P : Frame39 n h i) (T : Module.End ℂ (ℍ → ℂ))
    (e : ∀ x, ∃ y, P.view y = T (P.view x)) (x) :
    P.view (P.induce T e x) = T (P.view x) := (e x).choose_spec

namespace Decomp39
variable (D : Decomp39)

def op (n : ℕ) (h : Bool) (i : ℕ) (a : Op34 n) : Module.End ℂ (Vec34 (D.B n h i).d) :=
  if sf : Squarefree n then
    match a with
    | none => (D.B n h i).induce (actLin36 sf.ne_zero ModularGroup.S h (key39 h i)) (D.moveW sf h i)
    | some p =>
      let _ : Fact p.val.Prime := ⟨p.property.1⟩
      (D.B n h i).induce (heckeLin39 p.val) (D.moveH sf p.property.2 h i)
  else 0

theorem hecke (n : ℕ) (h : Bool) (i : ℕ) (p : ℕ) [Fact p.Prime] (cp : Nat.Coprime n p)
    (x : Vec34 (D.B n h i).d) (z : ℍ) :
    pull33 ((D.B n h i).φ (D.op n h i (some ⟨p,Fact.out,cp⟩) x)) z =
      action33 p ((D.B n h i).φ x) z := by
  by_cases sf : Squarefree n
  · rw [op,dif_pos sf]
    exact congrFun (((D.B n h i).induced (heckeLin39 p) (D.moveH sf cp h i) x).trans
      (heckeVal39 _)) z
  rw [(D.B n h i).empty sf x,map_zero,map_zero]
  simp [action33,dilate31,pull33]

theorem flip (sf : Squarefree n) (h : Bool) (i : ℕ) (x : Vec34 (D.B n h i).d) :
    (D.B n h i).view (D.op n h i none x) =
    act36 sf.ne_zero ModularGroup.S h (key39 h i) ((D.B n h i).view x) := by
  rw [op,dif_pos sf]
  exact (D.B n h i).induced _ (D.moveW sf h i) x

theorem fricke (hn : n ≠ 0) (h : Bool) (i : ℕ) (x : Vec34 (D.B n h i).d) (z : ℍ) :
    pull33 ((D.B n h i).φ x) (W33 hn z) =
      phase33 h (key39 h i) z * pull33 ((D.B n h i).φ (D.op n h i none x)) z := by
  by_cases sf : Squarefree n
  · have b : ModularGroup.S • zoom33 hn z = W33 hn z := by
      apply UpperHalfPlane.ext
      rw [sl33,wcoe33]
      simp [hd33,ModularGroup.S,zoom33]
    have e : hd33 ModularGroup.S (zoom33 hn z) = (n:ℂ)*z := by
      simp [hd33,ModularGroup.S,zoom33]
    change (D.B n h i).view x (W33 hn z) =
      phase33 _ _ _ * (D.B n h i).view (D.op n h i none x) z
    rw [D.flip sf,act36,Slash33,b,e,phase_mul33 hn,← mul_assoc,unitphase33,one_mul]
  rw [(D.B n h i).empty sf x,map_zero,map_zero]
  simp [pull33]

end Decomp39

end Spec
end Estimate
end MX19
