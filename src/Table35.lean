import Local35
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

structure Refined35 (S : Spectrum34 U) where
  ops : ∀ {n}, (sf : Squarefree n) → ∀ h i, (S.block n h i).Extra35 S.a sf
  four : ∀ {n}, (sf : Squarefree n) → ∀ h i, (ops sf h i).Fourier
  num : ∀ {n}, (sf : Squarefree n) → ∀ h i, (ops sf h i).Scalars

namespace Refined35
variable {S : Spectrum34 U} (T : Refined35 S)

abbrev pick (sf : Squarefree n) (h : Bool) (i : ℕ) := (T.ops sf h i).pick
abbrev vec (sf : Squarefree n) (j : S.I n h) :=
  (T.pick sf h j.1).B j.2
def form (sf : Squarefree n) (j : S.I n h) : Field31 :=
  (S.block n h j.1).φ (T.vec sf j)
theorem norm (sf : Squarefree n) (j : S.I n h) :
    pet32 (μ33 n) (T.form sf j) (T.form sf j) = 1 := by
  rw [form,(S.block n h j.1).iso,inner_self_eq_norm_sq_to_K]
  have q : ‖(T.vec sf j).val‖ = 1 := (T.pick sf h j.1).B.orthonormal.norm_eq_one j.2
  simp [q]

theorem ortho (sf : Squarefree n) (i j : S.I n h) (k : ℕ)
    (hi : (S.block n h i.1).fits k) (hj : (S.block n h j.1).fits k) (ne : i ≠ j) :
    pet32 (μ33 n) (T.form sf i) (T.form sf j) = 0 := by
  obtain ⟨l,u⟩ := i
  obtain ⟨m,v⟩ := j
  by_cases e : l=m
  · subst m
    have t : v ≠ u := fun e => ne (by subst v;rfl)
    rw [form,form,(S.block n h l).iso]
    exact (T.pick sf h l).B.orthonormal.inner_eq_zero t
  exact S.orth sf hi hj e _ _


def row (sf : Squarefree n) (j : S.I n h) : Row34 :=
  ⟨T.form sf j,(S.block n h j.1).k,(S.block n h j.1).ν,(T.num sf h j.1).L j.2,
    (T.ops sf h j.1).odd j.2⟩
theorem sign (sf : Squarefree n) (j : S.I n h) (mh : h = false) (u y : ℝ) (hy : 0 < y) :
    (T.row sf j).F (-u) y = (if (T.row sf j).odd then -1 else 1) * (T.row sf j).F u y :=
  (T.ops sf h j.1).sign j.2 mh u y hy

def read (n : ℕ) (h : Bool) (f : ℕ) : Row34 :=
  if u : S.live n h f then T.row u.1 u.2.choose else ⟨0,0,0,0,false⟩
theorem read_code (sf : Squarefree n) (j : S.I n h) :
    T.read n h (S.code j) = T.row sf j := by
  have t : S.live n h (S.code j) := ⟨sf,j,rfl⟩
  rw [read,dif_pos t,S.inj t.2.choose_spec]

theorem short (n : ℕ) (h : Bool) (A : ℝ) :
    {i | S.live n h i ∧ (if h then ((T.read n h i).k:ℝ) ≤ A
       else (T.read n h i).ν ≤ A^2)}.Finite := by
  by_cases sf : Squarefree n
  · have u := (S.finite n sf h A).biUnion (fun i _ =>
      (Set.finite_range (fun j : (S.block n h i).Num => S.code (n:=n) (h:=h) ⟨i,j⟩)))
    apply u.subset
    rintro _ ⟨⟨_,⟨j,rfl⟩⟩,t⟩
    rw [T.read_code sf] at t
    exact Set.mem_iUnion₂.mpr ⟨j.1,⟨S.size sf j,t⟩,j.2,rfl⟩
  simp [Spectrum34.live,sf]

def seeds : Seeds32 := fun n h =>
  { live := S.live n h
    fresh := fun _ => True
    k := fun i => (T.read n h i).k
    ν := fun i => (T.read n h i).ν
    F := fun i => (T.read n h i).F
    L := fun i => (T.read n h i).L
    odd := fun i => (T.read n h i).odd
    finite := T.short n h
    admissible := by
      rintro _ ⟨sf,j,rfl⟩
      rw [T.read_code sf]
      exact S.bounds sf (S.size sf j)
    periodic := by
      rintro _ ⟨sf,j,rfl⟩
      rw [T.read_code sf]
      exact (T.four sf h j.1).periodic (T.vec sf j)
    cont := by
      rintro _ ⟨sf,j,rfl⟩
      rw [T.read_code sf]
      exact (T.four sf h j.1).cont (T.vec sf j)
    separation := by
      rintro _ ⟨sf,j,rfl⟩ m hm
      rw [T.read_code sf]
      exact ⟨(T.four sf h j.1).first (T.vec sf j) * ((T.row sf j).L m:ℂ),
        (T.ops sf h j.1).coeff (T.four sf h j.1) (T.num sf h j.1) j.2 m hm⟩
    eigen := by
      rintro _ ⟨sf,j,rfl⟩ _ m hm t ht
      rw [T.read_code sf]
      let b := T.num sf h j.1
      exact fromPrime35 (b.law j.2) (b.euler j.2).lambda_one31
        ((T.ops sf h j.1).recurrence (T.four sf h j.1) b j.2 t ht) m hm
    euler := by
      intro i u _
      have m : S.live n h i := u
      rw [read,dif_pos m]
      exact (T.num m.1 h m.2.choose.1).euler m.2.choose.2
    law := by
      rintro _ ⟨sf,j,rfl⟩ _
      rw [T.read_code sf]
      exact (T.num sf h j.1).law j.2 }

theorem fcode (sf : Squarefree n) (j : S.I n h) :
    (T.seeds n h).F (S.code j) = T.form sf j := by
  change (T.read n h (S.code j)).F = _
  rw [T.read_code sf];rfl

theorem lcode (sf : Squarefree n) (j : S.I n h) :
    (T.seeds n h).L (S.code j) =
      (T.num sf h j.1).L j.2 := by
  change (T.read n h (S.code j)).L = _
  rw [T.read_code sf];rfl

theorem rights (sf : Squarefree n) (j : S.I n h) (k : ℕ) :
    rightWeight32 (T.seeds) n h k (S.code j) ↔ (S.block n h j.1).fits k := by
  have t : keep32 (T.seeds) n h (S.code j) := ⟨⟨sf,j,rfl⟩,trivial⟩
  rw [rightWeight32,and_iff_right t]
  change (h=true → (T.read n h (S.code j)).k = k) ↔ _
  rw [T.read_code sf];rfl

theorem listed {k j : ℕ} (t : rightWeight32 (T.seeds) n h k j) :
    ∃ i : S.I n h, S.code i = j ∧ (S.block n h i.1).fits k := by
  obtain ⟨sf,i,rfl⟩ := (show S.live n h j from t.1.1)
  exact ⟨i,rfl,(T.rights sf i k).mp t⟩

theorem primes (sf : Squarefree n) {j : ℕ} (t : keep32 (T.seeds) n h j) :
    GoodEigen33 n ((T.seeds n h).F j) ((T.seeds n h).L j) := by
  obtain ⟨_,i,rfl⟩ := (show S.live n h j from t.1)
  rw [T.fcode sf,T.lcode sf]
  exact (T.ops sf h i.1).good (T.num sf h i.1) i.2

end Refined35

end Spec

end Estimate
end MX19
