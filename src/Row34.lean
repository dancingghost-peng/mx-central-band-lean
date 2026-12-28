import Spectrum34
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
def mult34 (χ : Op34 n → ℝ) (other : ℕ → ℝ) (m : ℕ) : ℝ :=
  if a : m.Prime ∧ Nat.Coprime n m then χ (some ⟨m,a⟩) / Real.sqrt m else other m

structure Line34 (S : Spectrum34 U) (n : ℕ) (h : Bool) where
  i : ℕ
  v : (S.block n h i).K
  norm : ‖v‖ = 1
  χ : Op34 n → ℝ
  eigen : ∀ j, (S.block n h i).T j v = (χ j:ℂ) • v.val

namespace Line34
variable {S : Spectrum34 U} (x : Line34 S n h)
abbrev F := (S.block n h x.i).φ x.v
abbrev k := (S.block n h x.i).k
abbrev ν := (S.block n h x.i).ν
theorem applyT (j : Op34 n) (z : ℍ) :
    pull33 ((S.block n h x.i).φ ((S.block n h x.i).T j x.v)) z =
    (x.χ j:ℂ) * pull33 x.F z := by
  rw [x.eigen,map_smul];rfl

theorem good (other : ℕ → ℝ) : GoodEigen33 n x.F (mult34 x.χ other) := by
  intro p hp cp z
  have e : p.Prime ∧ Nat.Coprime n p := ⟨hp.out,cp⟩
  rw [show action33 p x.F z = _ from
    ((S.block n h x.i).hecke p cp x.v z).symm,x.applyT,mult34,dif_pos e]
  have := hp.out.pos
  field_simp
theorem flip : Reflect33 n h x.k x.F := by
  intro ne
  refine ⟨(x.χ none:ℂ),?_⟩
  intro z
  rw [F,(S.block n h x.i).fricke ne,x.applyT]
end Line34

structure Local34 {S : Spectrum34 U} (x : Line34 S n h) where
  other : ℕ → ℝ
  odd : Bool
  sign : h = false → ∀ u y : ℝ, 0 < y → x.F (-u) y = (if odd then -1 else 1) * x.F u y
  periodic : ∀ y : ℝ, 0 < y → Function.Periodic (fun u => x.F u y) 1
  cont : ∀ y : ℝ, 0 < y → Continuous (fun u => x.F u y)
  first : ℂ
  coeff : ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
    scaled31 x.F m t = (first * (mult34 x.χ other m:ℂ)) * shape31 h x.k x.ν t
  euler : Euler31 n h (mult34 x.χ other)
  one : mult34 x.χ other 1 = 1
  law : hecke31 n (mult34 x.χ other)

abbrev Charts34 {U : CuspSpace32} (S : Spectrum34 U) :=
  ∀ {n}, Squarefree n → ∀ {h}, (x : Line34 S n h) → Local34 x
structure Row34 where
  F : Field31
  k : ℕ
  ν : ℝ
  L : ℕ → ℝ
  odd : Bool

namespace Spectrum34
variable (S : Spectrum34 U)
def line (sf : Squarefree n) (j : S.I n h) : Line34 S n h where
  i := j.1
  v := S.vec sf j
  norm := (S.pick sf h j.1).B.orthonormal.norm_eq_one j.2
  χ := S.eig sf j
  eigen := (S.pick sf h j.1).ev j.2
variable (C : Charts34 S)
def row (sf : Squarefree n) (j : S.I n h) : Row34 :=
  let u := C sf (S.line sf j)
  ⟨S.form sf j,(S.block n h j.1).k,(S.block n h j.1).ν,mult34 (S.eig sf j) u.other,u.odd⟩
def live (n : ℕ) (h : Bool) (f : ℕ) := Squarefree n ∧ ∃ j : S.I n h, S.code j = f
def read (n : ℕ) (h : Bool) (f : ℕ) : Row34 :=
  if u : S.live n h f then S.row C u.1 u.2.choose else ⟨0,0,0,0,false⟩
theorem read_code (sf : Squarefree n) (j : S.I n h) :
    S.read C n h (S.code j) = S.row C sf j := by
  have t : S.live n h (S.code j) := ⟨sf,j,rfl⟩
  rw [read,dif_pos t,S.inj t.2.choose_spec]

theorem short (n : ℕ) (h : Bool) (A : ℝ) :
    {i | S.live n h i ∧ (if h then ((S.read C n h i).k:ℝ) ≤ A
       else (S.read C n h i).ν ≤ A^2)}.Finite := by
  by_cases sf : Squarefree n
  · have u := (S.finite n sf h A).biUnion (fun i _ =>
      (Set.finite_range (fun j : (S.block n h i).Num => S.code (n:=n) (h:=h) ⟨i,j⟩)))
    apply u.subset
    rintro _ ⟨⟨_,⟨j,rfl⟩⟩,t⟩
    rw [S.read_code C sf] at t
    exact Set.mem_iUnion₂.mpr ⟨j.1,⟨S.size sf j,t⟩,j.2,rfl⟩
  simp [live,sf]
end Spectrum34

end Spec

end Estimate
end MX19
