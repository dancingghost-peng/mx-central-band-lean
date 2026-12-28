import Rec35
import Ops35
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

namespace Piece34.Extra35
variable {P : Piece34 U n h} {a : Cusp33 U} {sf : Squarefree n} (D : P.Extra35 a sf)

def primeOp (p : ℕ) (hp : p.Prime) : Module.End ℂ ↥P.K :=
  if c : n.Coprime p then D.op (.inl (some ⟨p,hp,c⟩))
  else D.A (some ⟨p,hp,by
    by_contra v
    exact c (hp.coprime_iff_not_dvd.mpr v).symm⟩)

def primeValue (j : P.Num) (p : ℕ) (hp : p.Prime) : ℝ :=
  if c : n.Coprime p then D.pick.L j (.inl (some ⟨p,hp,c⟩)) / Real.sqrt p
  else D.pick.L j (.inr (some ⟨p,hp,by
    by_contra v
    exact c (hp.coprime_iff_not_dvd.mpr v).symm⟩))

def scale (n p : ℕ) : ℝ := if n.Coprime p then Real.sqrt p else 1

theorem primeEv (j : P.Num) (hp : p.Prime) :
    D.primeOp p hp (D.pick.B j) = ((scale n p * D.primeValue j p hp:ℝ):ℂ) • D.pick.B j := by
  unfold primeOp scale primeValue
  by_cases c : n.Coprime p
  · rw [dif_pos c,if_pos c,dif_pos c]
    have e := D.pick.ev j (.inl (some ⟨p,hp,c⟩))
    rw [e]
    congr 2
    have := hp.pos
    field_simp
  rw [dif_neg c,if_neg c,dif_neg c,one_mul]
  exact D.pick.ev j (.inr (some ⟨p,hp,by by_contra v;exact c (hp.coprime_iff_not_dvd.mpr v).symm⟩))

structure Fourier where
  periodic : ∀ x : P.K, ∀ y : ℝ, 0 < y → Function.Periodic (fun u => P.φ x u y) 1
  cont : ∀ x : P.K, ∀ y : ℝ, 0 < y → Continuous (fun u => P.φ x u y)
  first : P.K → ℂ
  shape : ∀ x : P.K, ∀ t : ℝ, 0 < t →
    scaled31 (P.φ x) 1 t = first x * shape31 h P.k P.ν t
  shift : ∀ (x : P.K) (p : ℕ) (hp : p.Prime) (m : ℕ), 0 < m → ∀ t : ℝ, 0 < t →
    scaled31 (P.φ (D.primeOp p hp x)) m t =
    (scale n p:ℂ) * (scaled31 (P.φ x) (p*m) t +
       if n.Coprime p ∧ p ∣ m then scaled31 (P.φ x) (m/p) t else 0)

structure Scalars where
  L : P.Num → ℕ → ℝ
  prime : ∀ (j : P.Num) (p : ℕ) (hp : p.Prime), L j p = D.primeValue j p hp
  euler : ∀ j, Euler31 n h (L j)
  law : ∀ j, hecke31 n (L j)

variable (F₀ : D.Fourier) (B : D.Scalars)
include F₀ in
theorem recurrence (j : P.Num) (t : ℝ) (ht : 0 < t) :
    Rec35 n (B.L j) (fun m => scaled31 (P.φ (D.pick.B j)) m t) := by
  intro p hp m hm
  have e := F₀.shift (D.pick.B j) p hp m hm t ht
  rw [D.primeEv j hp,Submodule.coe_smul,map_smul,scaledSmul35,
    Complex.ofReal_mul,mul_assoc] at e
  rw [B.prime j p hp]
  exact mul_left_cancel₀ (show (scale n p:ℂ) ≠ 0 by
    have := hp.pos
    apply Complex.ofReal_ne_zero.mpr
    unfold scale
    split <;> positivity) e

theorem coeff (j : P.Num) (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t) :
    scaled31 (P.φ (D.pick.B j)) m t =
    (F₀.first (D.pick.B j) * (B.L j m:ℂ)) * shape31 h P.k P.ν t := by
  have e := fromPrime35 (B.law j) (B.euler j).lambda_one31 (D.recurrence F₀ B j t ht) m hm
  rw [e,F₀.shape _ t ht]
  ring

theorem good (j : P.Num) : GoodEigen33 n (P.φ (D.pick.B j)) (B.L j) := by
  intro p hp cp z
  have v := D.primeEv j hp.out
  rw [primeOp,dif_pos cp] at v
  have e : P.T (some ⟨p,hp.out,cp⟩) (D.pick.B j) =
      ((scale n p * D.primeValue j p hp.out:ℝ):ℂ) • (D.pick.B j).val := congrArg Subtype.val v
  rw [← P.hecke p cp,e,map_smul,B.prime j p hp.out,scale,if_pos cp]
  rfl
end Piece34.Extra35

end Spec

end Estimate
end MX19
