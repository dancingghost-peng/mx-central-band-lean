import Amp41
import Growth41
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
def row41 (Q q : ℕ) (a : ℕ → ℂ) (g : ℕ → ℝ) :=
  ∑ b ∈ Finset.range (2*Q^8+1),
     if b^2 ≡ (Q^8)^2 [MOD q] then (g b:ℂ)*a b else 0

theorem ampUpper41 {R : Finset ℕ} {Q : ℕ} (u : 4 < Q)
    (pr : ∀ q ∈ R, q < 2*Q) (a : ℕ → ℂ) (g : ℕ → ℝ)
    (b : 0 ≤ T) (each : ∀ q ∈ R, Q * ‖row41 Q q a g‖ ≤ T) :
    ‖amp41 R Q a g‖ ≤ 2*T := by
  have sub : R ⊆ Finset.range (2*Q) := fun q v => mem_range.mpr (pr q v)
  have c := Finset.card_le_card sub
  rw [card_range] at c
  have r : (R.card:ℝ) ≤ 2*Q := by exact_mod_cast c
  have qp : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  rw [ampExpand41]
  apply le_of_mul_le_mul_left _ qp
  calc
    _ ≤ (Q:ℝ) * ∑ q ∈ R, ‖row41 Q q a g‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) qp.le
    _ ≤ ∑ _ ∈ R, T := by rw [mul_sum];exact sum_le_sum each
    _ = R.card*T := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*Q*T := mul_le_mul_of_nonneg_right r b
    _ = _ := by ring

structure BB41 (p : ℕ) (x : ℝ) where
  J : Finset (Fin 5)
  top : 0 ∈ J
  degree : 2 ≤ J.card
  a : ℕ → ℂ
  atZero : a 0 = 0
  atP : ∀ m, a (p^m) = (local41 J x m : ℂ)
  R : ℕ → Finset ℕ
  primes : ∀ᶠ d : ℕ in atTop, ∀ q ∈ R d,
    Nat.Prime q ∧ p^d ≤ q ∧ q < 2*p^d ∧ q ≠ p
  supply : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    c*(p:ℝ)^d ≤ (R d).card * Real.log ((p:ℝ)^d)
  g : ℝ → ℝ
  normed : g 1 = 1
  bounded : ∀ t, |g t| ≤ 1
  absSum : ∀ T : ℝ, (p:ℝ)^8 < T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∑ b ∈ Finset.range (2*(p^d)^8+1), ‖a b‖ ≤ C*T^d
  dual : ∀ T : ℝ, (p:ℝ)^8 < T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ q ∈ R d, (p:ℝ)^d * ‖row41 (p^d) q a (fun b => g ((b:ℝ)/((p:ℝ)^d)^8))‖ ≤ C*T^d
end Spec
end Estimate
end MX19
