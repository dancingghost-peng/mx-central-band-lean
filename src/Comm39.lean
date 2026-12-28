import Ops39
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

theorem fullRaised39 (sf : Squarefree n) (hp : p.Prime) (cp : n.Coprime p)
    (v : F ∈ U39 n h k) (w : G ∈ U39 n h k) {A B : Field31}
    (e : pull33 A = act36 sf.ne_zero ModularGroup.S h k (pull33 F))
    (t : pull33 B = act36 sf.ne_zero ModularGroup.S h k (pull33 G)) :
    pet32 (μ33 (n*p)) G (dilate31 p F) = pet32 (μ33 (n*p)) B (dilate31 p A) := by
  have sp := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
  obtain ⟨b,u⟩ := AL36.existsRep sp (dvd_mul_right n p)
  obtain ⟨d,hd,z⟩ := u.move (dvd_refl n) hp.ne_zero
  apply actPet36 u regular38 sp ((cusp33 regular38).forms.stay sp hp w)
    ((cusp33 regular38).forms.go sp hp v)
  · exact t.trans (agree36 (AL36.full sf) (u.lower (dvd_refl n)) w.2)
  funext x
  rw [zoomval33 hp.ne_zero,e,z h k F x]
  exact congrFun (agree36 (AL36.full sf) hd v.2) _

namespace Decomp39
variable (D : Decomp39)

theorem good (sf : Squarefree n) (h : Bool) (i : ℕ) (hp : p.Prime) (hq : q.Prime)
    (cp : n.Coprime p) (cq : n.Coprime q) (ne : p ≠ q) :
    Commute (D.op n h i (some ⟨p,hp,cp⟩)) (D.op n h i (some ⟨q,hq,cq⟩)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have s : Squarefree (n*p*q) :=
    (Nat.squarefree_mul (cq.mul_left ((Nat.coprime_primes hp hq).mpr ne))).mpr
      ⟨(Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩,hq.squarefree⟩
  have t : Squarefree (n*q*p) := by rwa [mul_right_comm]
  let P := D.B n h i
  let T := D.op n h i (some ⟨p,hp,cp⟩)
  let Q := D.op n h i (some ⟨q,hq,cq⟩)
  apply LinearMap.ext
  intro x
  change T (Q x) = Q (T x)
  apply ext_inner_right ℂ
  intro y
  rw [← P.iso,← P.iso]
  have e := twoTrace39 s (P.mem x) (P.mem y) (P.mem (Q x))
    (D.hecke n h i q cq x) (D.hecke n h i p cp (Q x))
  have b := twoTrace39 t (P.mem x) (P.mem y) (P.mem (T x))
    (D.hecke n h i p cp x) (D.hecke n h i q cq (T x))
  rw [mul_right_comm n q p,mul_comm q p] at b
  exact e.trans b.symm

theorem mixed (sf : Squarefree n) (h : Bool) (i : ℕ) (hp : p.Prime) (cp : n.Coprime p) :
    Commute (D.op n h i (some ⟨p,hp,cp⟩)) (D.op n h i none) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sp := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
  let P := D.B n h i
  let W := D.op n h i none
  let T := D.op n h i (some ⟨p,hp,cp⟩)
  have inv (x : Vec34 P.d) : W (W x) = x := by
    apply P.inj
    unfold W P
    rw [D.flip sf,D.flip sf]
    exact (AL36.full sf).twice (P.mem x).2
  have e (x y : Vec34 P.d) : ⟪T x,y⟫ = ⟪T (W x),W y⟫ := by
    have t := fullRaised39 (A:=P.φ (W x)) (B:=P.φ (W y)) sf hp cp (P.mem x) (P.mem y)
      (D.flip sf h i x) (D.flip sf h i y)
    rw [← matchTrace39 sp (P.mem x) (P.mem y) (D.hecke n h i p cp x),
      ← matchTrace39 sp (P.mem (W x)) (P.mem (W y)) (D.hecke n h i p cp (W x))] at t
    rw [← P.iso,← P.iso]
    exact t
  have iso (x y : Vec34 P.d) : ⟪x,y⟫ = ⟪W x,W y⟫ := by
    rw [← P.iso,← P.iso]
    exact actPet36 (AL36.full sf) regular38 sf (P.mem y) (P.mem x)
      (D.flip sf h i y) (D.flip sf h i x)
  apply LinearMap.ext
  intro x
  change T (W x) = W (T x)
  apply ext_inner_right ℂ
  intro y
  rw [e (W x) y,inv,iso (T x) (W y),inv]

theorem comm (n : ℕ) (h : Bool) (i : ℕ) :
    Pairwise (Function.onFun Commute (D.op n h i)) := by
  intro a b ne
  change Commute (D.op n h i a) (D.op n h i b)
  by_cases sf : Squarefree n
  · rcases a with _|⟨p,hp,cp⟩ <;> rcases b with _|⟨q,hq,cq⟩
    · exact False.elim (ne rfl)
    · exact (D.mixed sf h i hq cq).symm
    · exact D.mixed sf h i hp cp
    exact D.good sf h i hp hq cp cq (by intro eq;subst q;exact ne rfl)
  simp only [op,dif_neg sf]
  exact Commute.refl _
end Decomp39

end Spec
end Estimate
end MX19
