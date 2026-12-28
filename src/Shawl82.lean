import Path81
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open scoped ContDiff
def bump (x : ℝ) :=
  smoothTransition (10*x-11) * smoothTransition (19-10*x)
theorem bump_rng (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
theorem bump_one {x : ℝ} (hx : 6/5 ≤ x) (hy : x ≤ 9/5) : bump x = 1 := by
  rw [bump,smoothTransition.one_of_one_le (show 1≤10*x-11 by linarith),
    smoothTransition.one_of_one_le (show 1≤19-10*x by linarith),one_mul]
theorem bump_strip {x : ℝ} (h : bump x ≠ 0) : 11/10 < x ∧ x < 19/10 := by
  rw [bump] at h
  constructor
  · by_contra! h'
    exact h (by rw [smoothTransition.zero_of_nonpos (show 10*x-11≤0 by linarith),zero_mul])
  · by_contra! h'
    exact h (by rw [smoothTransition.zero_of_nonpos (show 19-10*x≤0 by linarith),mul_zero])
theorem bump_supp : tsupport bump ⊆ Set.Icc (11/10) (19/10) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨(bump_strip hx).1.le,(bump_strip hx).2.le⟩
theorem bump_diff : ContDiff ℝ ∞ bump := by
  exact (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 10*x-11) by fun_prop)).mul
    (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 19-10*x) by fun_prop))

def wraps (q : ℕ) : ℝ :=
  let R : ℝ := 2^(Nat.log 2 q)
  if 2*(q:ℝ) ≤ 3*R then 5/6*R else 5/4*R

theorem wraps_inside (hq : 0<q) :
    0 < wraps q ∧ 6/5*wraps q ≤ q ∧ (q:ℝ) ≤ 9/5*wraps q := by
  have hl : (2:ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
  have hh : (q:ℝ) < 2^(Nat.log 2 q + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) q
  rw [pow_succ] at hh
  unfold wraps
  dsimp only
  split <;> exact ⟨by positivity,by linarith,by linarith⟩

end MX82

