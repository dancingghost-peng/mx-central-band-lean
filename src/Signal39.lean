import Dense39
import Ball39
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

namespace Decomp39
variable (D : Decomp39)

def signal (h : Bool) (i : ℕ) (f : ℍ → ℂ) :=
  h = false → f = 0 ∨ (Live37 (1/4+D.ν i) ∧ Mode39 (1/4+D.ν i) f)

theorem nativeSignal (sf : Squarefree n) (h : Bool) (i : ℕ) (x : Vec34 (D.B n h i).d) :
    D.signal h i (pull33 ((D.B n h i).φ x)) := by
  intro e
  subst h
  by_cases b : (D.B n false i).d = 0
  · left;rw [empty36 b x,map_zero];rfl
  obtain ⟨y,z,r⟩ := (D.B n false i).nonzero b
  have u := (D.eqn sf i b y).live z r
  have v : 0 < 1/4 + D.ν i := by linarith [D.bound sf i b]
  exact Or.inr ⟨u,fun t ht => (D.eqn sf i b x).mean u v
    (reg38.cont _ ((D.B n false i).mem x).1) ht⟩

theorem off (sf : Squarefree n) (w : fits39 h j (key39 h i)) (ne : j ≠ i)
    (g : G ∈ U39 n h (key39 h i)) (s : D.signal h i (pull33 G))
    (y : Vec34 (D.B n h j).d) :
    pet32 (μ33 n) ((D.B n h j).φ y) G = 0 := by
  cases h
  · obtain (e|⟨l,r⟩) := s rfl
    · rw [μ33,Ω33,pet33];simp [dot33,e]
    obtain (e|⟨l',r'⟩) := D.nativeSignal sf false j y rfl
    · rw [μ33,Ω33,pet33];simp [dot33,e]
    have b : 1/4 + D.ν j ≠ 1/4 + D.ν i := fun t => ne (D.distinct (add_left_cancel t))
    obtain ⟨t,ht,_,z⟩ := separated37 l' l b
    exact radialOrth36 regular38 reg38 sf ((D.B n false j).mem y) g (r' t ht) (r t ht) z
  exact (ne (w rfl)).elim

theorem orth (sf : Squarefree n) (wi : fits39 h i k) (wj : fits39 h j k) (ne : i ≠ j)
    (x : Vec34 (D.B n h i).d) (y : Vec34 (D.B n h j).d) :
    pet32 (μ33 n) ((D.B n h i).φ x) ((D.B n h j).φ y) = 0 :=
  D.off sf (fun e => (wi e).trans (wj e).symm) ne ((D.B n h j).mem y)
    (D.nativeSignal sf h j y) x

theorem project (sf : Squarefree n) (g : G ∈ U39 n h (key39 h i))
    (s : D.signal h i (pull33 G)) :
    (D.B n h i).view ((D.B n h i).coeff G) = pull33 G := by
  let P := D.B n h i
  let Y := P.φ (P.coeff G)
  have y : Y ∈ U39 n h (key39 h i) := P.mem _
  have v := submem34 g y
  have e : pull33 (G-Y) = 0 := by
    apply D.vanish sf v
    intro j w x
    rw [subpair34 regular38 sf g y ((D.B n h j).fit w x)]
    by_cases q : j = i
    · subst j
      exact sub_eq_zero.mpr ((P.dual g x).trans (P.iso _ x).symm)
    have u := D.orth sf (show fits39 h i (key39 h i) from fun _ => rfl) w (Ne.symm q) (P.coeff G) x
    rw [← swap33 n G,D.off sf w q g s x,star_zero]
    exact sub_eq_zero.mpr u.symm
  exact (sub_eq_zero.mp (show pull33 G - pull33 Y = 0 from e)).symm
end Decomp39

end Spec
end Estimate
end MX19
