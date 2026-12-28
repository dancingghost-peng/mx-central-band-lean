import Rows
open Finset
noncomputable section
namespace MX
set_option autoImplicit false

theorem residue_sum (Q : Finset ℕ) {X n : ℕ} (hn : n < X) :
    ∑ q ∈ Q, |residue X q n| ≤
      ((X-n).divisors.card:ℝ) + ∑ q ∈ Q, 1/(Nat.totient q:ℝ) := by
  have hsub : (Q.filter fun q => n%q = X%q) ⊆ (X-n).divisors := by
    intro q h
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn.le).mp (mem_filter.mp h).2,by omega⟩
  calc
    _ ≤ ∑ q ∈ Q, ((if n%q = X%q then (1:ℝ) else 0) + 1/(Nat.totient q:ℝ)) := by
      apply sum_le_sum
      intro q _
      unfold residue
      apply (abs_sub _ _).trans
      apply add_le_add
      · split <;> norm_num
      · split
        · exact (abs_of_nonneg (by positivity)).le
        · rw [abs_zero]; positivity
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      gcongr

def boundaryCharge (b : Finset Four) (Q : Finset ℕ) (X : ℕ) :=
  ∑ a ∈ b, (1/4:ℝ) * (((X-a.prod).divisors.card:ℝ) + ∑ q ∈ Q, 1/(Nat.totient q:ℝ))

theorem boundary_bound (b : Finset Four) (Q : Finset ℕ) {X t : ℕ} (h : t < X) :
    ∑ q ∈ Q, |signedRows b X q t| ≤ boundaryCharge b Q X := by
  unfold signedRows boundaryCharge
  apply (sum_le_sum (s:=Q) (fun q _ => abs_sum_le_sum_abs
    (fun a : Four => if 1 ≤ a.prod ∧ a.prod ≤ t then -(1:ℝ)/4 * residue X q a.prod else 0) b)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases ht : 1 ≤ a.prod ∧ a.prod ≤ t
  · simp only [if_pos ht, abs_mul, ← mul_sum]
    rw [show |-(1:ℝ)/4| = 1/4 by norm_num]
    exact mul_le_mul_of_nonneg_left (residue_sum Q (ht.2.trans_lt h)) (by norm_num)
  · simp only [if_neg ht, abs_zero, sum_const_zero]
    positivity
end MX
