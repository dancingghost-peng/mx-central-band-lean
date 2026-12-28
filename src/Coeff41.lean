import NegHol41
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
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
theorem zeroRec41 {L : ℕ → ℝ} {c : ℕ → ℂ} (u : Rec35 n L c) (one : c 1 = 0) :
    ∀ m, 0 < m → c m = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    by_cases b : r = 1
    · rwa [b]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd b
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hr.ne')
    have lt : m < p*m := by nlinarith [hp.one_lt]
    have a := u p hp m hm
    rw [ih m lt hm,mul_zero] at a
    by_cases v : n.Coprime p ∧ p ∣ m
    · rw [if_pos v,ih (m/p) (lt_of_le_of_lt (Nat.div_le_self _ _) lt)
        (Nat.div_pos (Nat.le_of_dvd hm v.2) hp.pos),add_zero] at a
      exact a.symm
    rw [if_neg v,add_zero] at a
    exact a.symm

namespace Piece34.Extra35
variable {P : Piece34 U39 n h} {sf : Squarefree n} (D : P.Extra35 (cusp33 regular38) sf)

theorem rawRec41 (F₀ : D.Fourier) (j : P.Num) (t : ℝ) (ht : 0 < t) :
    Rec35 n (tab36 D j) (fun m => scaled31 (P.φ (D.pick.B j)) m t) := by
  intro p hp m hm
  have e := F₀.shift (D.pick.B j) p hp m hm t ht
  rw [D.primeEv j hp,Submodule.coe_smul,map_smul,scaledSmul35,
    Complex.ofReal_mul,mul_assoc] at e
  rw [tab36,dif_pos hp]
  exact mul_left_cancel₀ (show (scale n p:ℂ) ≠ 0 by
    have := hp.pos
    apply Complex.ofReal_ne_zero.mpr
    unfold scale
    split <;> positivity) e

theorem ev41 (j : P.Num) : GoodEigen33 n (P.φ (D.pick.B j)) (tab36 D j) := by
  intro p hp cp z
  have v := D.primeEv j hp.out
  rw [primeOp,dif_pos cp] at v
  have e : P.T (some ⟨p,hp.out,cp⟩) (D.pick.B j) =
      ((scale n p * D.primeValue j p hp.out:ℝ):ℂ) • (D.pick.B j).val := congrArg Subtype.val v
  rw [← P.hecke p cp,e,map_smul,tab36,dif_pos hp.out,scale,if_pos cp]
  rfl
end Piece34.Extra35
end Spec
end Estimate
end MX19
