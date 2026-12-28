import Stable34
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

variable {U : CuspSpace32} {n : ℕ} {h : Bool}

structure Spectrum34 (U : CuspSpace32) where
  a : Cusp33 U
  maass : ∀ n k l, U n false k = U n false l
  block : ∀ n h, ℕ → Piece34 U n h
  finite : ∀ n, Squarefree n → ∀ h (A : ℝ), {i | (block n h i).d ≠ 0 ∧
    (if h then ((block n h i).k:ℝ) ≤ A else (block n h i).ν ≤ A^2)}.Finite
  bounds : ∀ {n}, Squarefree n → ∀ {h i}, (block n h i).d ≠ 0 →
    (if h then 2 ≤ (block n h i).k ∧ Even (block n h i).k else -(7/64)^2 ≤ (block n h i).ν)
  orth : ∀ {n}, Squarefree n → ∀ {h k i j}, (block n h i).fits k → (block n h j).fits k →
    i ≠ j → ∀ x y, pet32 (μ33 n) ((block n h i).φ x) ((block n h j).φ y) = 0
  resolve : ∀ {n}, Squarefree n → ∀ {h k G}, G ∈ U n h k → ∀ ε : ℝ, 0 < ε →
    ∃ t : Finset ℕ, (∀ i ∈ t, (block n h i).fits k) ∧
      (∫ z in region33 n, ‖pull33 G z -
        ∑ i ∈ t, pull33 ((block n h i).φ ((block n h i).coeff G)) z‖^2) < ε

namespace Spectrum34
variable (S : Spectrum34 U)
abbrev I (n : ℕ) (h : Bool) := Σ i, (S.block n h i).Num
def code (j : S.I n h) := Nat.pair j.1 j.2.val
theorem inj : Function.Injective (S.code (n:=n) (h:=h)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change Nat.pair i x.val = Nat.pair j y.val at e
  rw [Nat.pair_eq_pair] at e
  obtain ⟨rfl,eq⟩ := e
  rw [Fin.ext eq]
abbrev pick (sf : Squarefree n) (h : Bool) (i : ℕ) :=
  (S.block n h i).choose S.a sf
abbrev vec (sf : Squarefree n) (j : S.I n h) :=
  (S.pick sf h j.1).B j.2
def form (sf : Squarefree n) (j : S.I n h) : Field31 :=
  (S.block n h j.1).φ (S.vec sf j)
def eig (sf : Squarefree n) (j : S.I n h) : Op34 n → ℝ := (S.pick sf h j.1).L j.2

theorem size (sf : Squarefree n) (j : S.I n h) : (S.block n h j.1).d ≠ 0 := by
  let t := S.vec sf j
  intro e
  have w : t.val = 0 := by
    ext i
    exact False.elim (by have u := i.isLt;omega)
  exact (S.pick sf h j.1).B.orthonormal.ne_zero j.2 (Subtype.ext w)

theorem norm (sf : Squarefree n) (j : S.I n h) :
    pet32 (μ33 n) (S.form sf j) (S.form sf j) = 1 := by
  rw [form,(S.block n h j.1).iso,inner_self_eq_norm_sq_to_K]
  have q : ‖(S.vec sf j).val‖ = 1 := (S.pick sf h j.1).B.orthonormal.norm_eq_one j.2
  simp [q]

theorem ortho (sf : Squarefree n) (i j : S.I n h) (k : ℕ)
    (hi : (S.block n h i.1).fits k) (hj : (S.block n h j.1).fits k) (ne : i ≠ j) :
    pet32 (μ33 n) (S.form sf i) (S.form sf j) = 0 := by
  obtain ⟨l,u⟩ := i
  obtain ⟨m,v⟩ := j
  by_cases e : l=m
  · subst m
    have t : v ≠ u := fun e => ne (by subst v;rfl)
    rw [form,form,(S.block n h l).iso]
    exact (S.pick sf h l).B.orthonormal.inner_eq_zero t
  exact S.orth sf hi hj e _ _

theorem ev (sf : Squarefree n) (j : S.I n h) (i : Op34 n) :
    (S.block n h j.1).φ ((S.block n h j.1).T i (S.vec sf j)) =
    (S.eig sf j i:ℂ) • S.form sf j := by
  unfold vec
  rw [(S.pick sf h j.1).ev j.2 i,map_smul];rfl
end Spectrum34

end Spec

end Estimate
end MX19
