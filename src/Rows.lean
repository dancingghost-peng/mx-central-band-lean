import Limit
noncomputable section
open Finset
namespace MX
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The label set may select ordered tuples by their original boxes.
Store the tuple once and project only at the end. -/
structure Four where
  u : ℕ
  j : ℕ
  k : ℕ
  v : ℕ
  deriving DecidableEq

def Four.prod (a : Four) := (a.k*a.j)*(a.u*a.v)

def Rough (z : ℝ) (n : ℕ) := 1 < n ∧ ∀ p ∈ n.primeFactors, z < p

structure Support (H : ℕ) where
  rows : Finset Four
  valid : ∀ a ∈ rows,
    let z := (H:ℝ)^(13/100:ℝ)
    Rough z a.u ∧ Rough z a.j ∧ Rough z a.k ∧ Rough z a.v ∧
    (H:ℝ)/(logScale H)^20 < a.prod ∧ a.prod ≤ H/2

def R4 {H : ℕ} (s : Support H) (n : ℕ) : ℝ :=
  ∑ a ∈ s.rows, if a.prod = n then -(1:ℝ)/4 else 0

def residue (X q n : ℕ) : ℝ :=
  (if n % q = X % q then 1 else 0) - if n.Coprime q then 1/(Nat.totient q:ℝ) else 0

def signedRows (rows : Finset Four) (X q t : ℕ) : ℝ :=
  ∑ a ∈ rows, if 1 ≤ a.prod ∧ a.prod ≤ t then -(1:ℝ)/4 * residue X q a.prod else 0

theorem project_four {H : ℕ} (s : Support H) (X q t : ℕ) :
    prefixSum (modelError (R4 s) X q) t = signedRows s.rows X q t := by
  change (∑ i ∈ range t, R4 s (i+1)*residue X q (i+1)) = _
  unfold R4 signedRows
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  split
  · rename_i h
    rw [sum_eq_single_of_mem (a.prod-1) (mem_range.mpr (by omega))]
    · simp [show a.prod-1+1 = a.prod by omega]
    · intro i _ hi
      simp [show a.prod ≠ i+1 by omega]
  · rename_i h
    apply sum_eq_zero
    intro i hi
    have ht := mem_range.mp hi
    simp [show a.prod ≠ i+1 by omega]

/-- The row partition may vary with the common endpoint, never with q.
Exact equality of the partition as a sum, with no loss of multiplicities. -/
theorem projection_partition {H : ℕ} (s : Support H)
    (I : Finset ℕ) (b : ℕ → Finset Four)
    (hd : (I: Set ℕ).PairwiseDisjoint b) (hu : I.biUnion b = s.rows)
    (X q t : ℕ) :
    prefixSum (modelError (R4 s) X q) t = ∑ i ∈ I, signedRows (b i) X q t := by
  rw [project_four]
  unfold signedRows
  rw [← hu, sum_biUnion hd]

theorem aggregate (I Q : Finset ℕ) (g : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (cost : ℕ → ℝ) {L : ℝ}
    (eq : ∀ q ∈ Q, g q = ∑ i ∈ I, f i q)
    (h : ∀ i ∈ I, ∑ q ∈ Q, |f i q| ≤ cost i)
    (hc : ∑ i ∈ I, cost i ≤ L) : ∑ q ∈ Q, |g q| ≤ L := by
  calc
    _ ≤ ∑ q ∈ Q, ∑ i ∈ I, |f i q| := by
      apply sum_le_sum
      intro q hq
      rw [eq q hq]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by rw [sum_comm]; exact (sum_le_sum h).trans hc
end MX
