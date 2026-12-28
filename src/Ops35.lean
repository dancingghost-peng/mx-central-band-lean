import Direct35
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

abbrev Bad35 (n : ℕ) := Option {p : ℕ // p.Prime ∧ p ∣ n}
abbrev All35 (n : ℕ) := Sum (Op34 n) (Bad35 n)

abbrev Sym35 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Module.End ℂ E) := T.IsSymmetric

namespace Piece34
variable (P : Piece34 U n h)

def good35 (a : Cusp33 U) (sf : Squarefree n) (i : Op34 n) : Module.End ℂ ↥P.K :=
  (P.T i).restrict (P.inv a sf i)

structure Extra35 (a : Cusp33 U) (sf : Squarefree n) where
  A : Bad35 n → Module.End ℂ ↥P.K
  symm : ∀ j, Sym35 (E:=↥P.K) (A j)
  commute : Pairwise (Function.onFun Commute A)
  mix : ∀ i j, Commute (P.good35 a sf i) (A j)
  square : ∀ x, A none (A none x) = x
  parity : h = false → ∀ x : P.K, ∀ u y : ℝ, 0 < y →
    P.φ (A none x) u y = P.φ x (-u) y

namespace Extra35
variable {P} {a : Cusp33 U} {sf : Squarefree n} (D : P.Extra35 a sf)

def op : All35 n → Module.End ℂ ↥P.K := Sum.elim (P.good35 a sf) D.A

theorem sym (i : All35 n) : Sym35 (E:=↥P.K) (D.op i) := by
  cases i with
  | inl i => exact (P.symmetric a sf i).restrict_invariant (P.inv a sf i)
  | inr j => exact D.symm j

theorem comm : Pairwise (Function.onFun Commute D.op) := by
  intro i j ne
  cases i with
  | inl i =>
    cases j with
    | inr j => exact D.mix i j
    | inl j =>
      change D.op (.inl i) * D.op (.inl j) = D.op (.inl j) * D.op (.inl i)
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact DFunLike.congr_fun (P.commute (show i ≠ j from fun e => ne (by rw [e]))) x.val
  | inr i =>
    cases j with
    | inl j => exact (D.mix j i).symm
    | inr j => exact D.commute (show i ≠ j from fun e => ne (by rw [e]))

structure Pick where
  B : OrthonormalBasis P.Num ℂ ↥P.K
  L : P.Num → All35 n → ℝ
  ev : ∀ j i, D.op i (B j) = (L j i:ℂ) • B j

def pick : D.Pick := by
  have t := simultaneous34 (E:=↥P.K) D.op D.sym D.comm
  exact ⟨t.choose,t.choose_spec.choose,t.choose_spec.choose_spec⟩

theorem pm (j : P.Num) : D.pick.L j (.inr none) = -1 ∨ D.pick.L j (.inr none) = 1 := by
  let c := D.pick.L j (.inr none)
  let x := D.pick.B j
  have e : D.A none x = (c:ℂ) • x := D.pick.ev j (.inr none)
  have t := D.square x
  rw [e,map_smul,e,smul_smul] at t
  have v : (c:ℂ)*c = 1 :=
    (smul_left_injective ℂ (D.pick.B.orthonormal.ne_zero j)) (t.trans (one_smul ℂ x).symm)
  have eq : c*c = 1 := by exact_mod_cast v
  exact mul_eq_zero.mp (show (c+1)*(c-1)=0 by nlinarith) |>.imp
    (fun h => by change c = _;linarith) (fun h => by change c = _;linarith)

def odd (j : P.Num) := decide (D.pick.L j (.inr none) = -1)
theorem sign (j : P.Num) (mh : h = false) (u y : ℝ) (hy : 0 < y) :
    P.φ (D.pick.B j) (-u) y = (if D.odd j then -1 else 1) * P.φ (D.pick.B j) u y := by
  have e : D.A none (D.pick.B j) = (D.pick.L j (.inr none):ℂ) • D.pick.B j :=
    D.pick.ev j (.inr none)
  rw [← D.parity mh _ _ _ hy,e,Submodule.coe_smul,map_smul]
  change (D.pick.L j (.inr none):ℂ) * _ = _
  rcases D.pm j with v|v <;> norm_num [odd,v]
end Extra35
end Piece34

end Spec

end Estimate
end MX19
