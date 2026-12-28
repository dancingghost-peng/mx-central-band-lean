import End43
import Costs42
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

abbrev Tab (s : Seeds32) (N : ℕ) (h : Bool) := s.basis32 N h
def key (s : Seeds32) (N : ℕ) (h : Bool) (i : ℕ) : ℕ × ℝ × Bool :=
  if h then ((Tab s N h).k i,0,false)
  else (0,(Tab s N h).ν i,(Tab s N h).odd i)
abbrev rows (s : Seeds32) (N : ℕ) (h : Bool) (U : ℝ) :=
  (Tab s N h).modes.capSet U
def link (N : ℕ) (h : Bool) (s r : Seeds32) (i j : ℕ) :=
  pet32 (μ33 N) (s.field32 N h i) (r.field32 N h j)

theorem live (hi : i ∈ rows s N h U) : s.live32 N h i :=
  ((Tab s N h).modes.cap_mem.mp hi).1

theorem sits (u : s.live32 N h i) (e : key s N h i = key r N h j) (v : j ∈ rows r N h U) :
    i ∈ rows s N h U := by
  rw [rows,Modes31.cap_mem] at v ⊢
  refine ⟨u,?_⟩
  cases h
  · change (Tab s N false).ν i ≤ U^2
    simp only [key,Bool.false_eq_true,if_false,Prod.mk.injEq] at e
    rw [e.2.1];exact v.2
  · change ((Tab s N true).k i:ℝ) ≤ U
    simp only [key,if_true,Prod.mk.injEq] at e
    rw [e.1];exact v.2

theorem actual (a : Ready42 s) (sf : Squarefree N) (u : s.live32 N h i) :
    ∃ z, pull33 (s.field32 N h i) z ≠ 0 := by
  by_contra! e
  have w : weight32 s N h ((Tab s N h).k i) i := ⟨u,fun _ => rfl⟩
  have t := a.basis.gram N sf h _ i i w w
  rw [Ω33,pet33] at t
  simp [dot33,e] at t

theorem parity (sf : Squarefree N) (a : Ready42 s) (b : Ready42 r)
    (u : s.live32 N false i) (v : r.live32 N false j)
    (ne : (Tab s N false).odd i ≠ (Tab r N false).odd j) : link N false s r i j = 0 := by
  have s₁ := a.basis.member N sf false 0 i ⟨u, by simp⟩
  have s₂ := b.basis.member N sf false 0 j ⟨v, by simp⟩
  have sign {F : Field31} {o : Bool} (e : Sign42 F o) (z : ℍ) :
      pull33 F (rev36 z) = (if o then -1 else 1)*pull33 F z := by
    unfold pull33
    have x : (rev36 z).re = -z.re := by simpa using congrArg Complex.re (revval36 z)
    have y : (rev36 z).im = z.im := by simpa using congrArg Complex.im (revval36 z)
    rw [x,y]; exact e z.re z.im z.im_pos
  have t := (revGeom36 N).integral sf ((cusp33 regular38).forms.st sf s₁ s₂)
  have flip (z : ℍ) : dot33 (s.field32 N false i) (r.field32 N false j) (rev36 z) =
      -dot33 (s.field32 N false i) (r.field32 N false j) z := by
    have e : Sign42 (s.field32 N false i) ((Tab s N false).odd i) := (a.cusp sf i u).1
    have f : Sign42 (r.field32 N false j) ((Tab r N false).odd j) := (b.cusp sf j v).1
    rw [dot33,sign e,sign f,dot33]
    cases hi : (Tab s N false).odd i <;> cases hj : (Tab r N false).odd j <;> simp [hi,hj] at ne ⊢
  simp_rw [flip,integral_neg] at t
  rw [link,μ33,Ω33,pet33]
  exact neg_eq_self.mp t.symm

theorem matchKey (sf : Squarefree N) (a : Ready42 s) (b : Ready42 r)
    (u : s.live32 N false i) (v : r.live32 N false j)
    (w : link N false s r i j ≠ 0) :
    key s N false i = key r N false j := by
  have o := of_not_not fun ne => w (parity sf a b u v ne)
  suffices ex : (Tab s N false).ν i = (Tab r N false).ν j by simp only [key,Bool.false_eq_true,if_false,o,ex]
  by_contra ne
  obtain ⟨x,hx⟩ := actual a sf u
  obtain ⟨y,hy⟩ := actual b sf v
  have e := (a.cusp sf i u).2
  have f := (b.cusp sf j v).2
  have l := e.live x hx
  have m := f.live y hy
  obtain ⟨t,ht,_,d⟩ := separated37 l m (fun h => ne (add_left_cancel h))
  have p : -(7/64:ℝ)^2 ≤ (Tab s N false).ν i := (Tab s N false).admissible i u
  have q : -(7/64:ℝ)^2 ≤ (Tab r N false).ν j := (Tab r N false).admissible j v
  have s₁ := a.basis.member N sf false 0 i ⟨u, by simp⟩
  have s₂ := b.basis.member N sf false 0 j ⟨v, by simp⟩
  apply w
  exact radialOrth36 regular38 reg38 sf s₁ s₂
    (e.mean l (show 0 < 1/4 + (Tab s N false).ν i by linarith) (reg38.cont _ s₁.1) ht)
    (f.mean m (show 0 < 1/4 + (Tab r N false).ν j by linarith) (reg38.cont _ s₂.1) ht) d

end MX90
