import Setup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Module
noncomputable section
open Finset Filter
open scoped Topology
namespace MX
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The same endpoint is used by every modulus. -/
def pref (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, x i

theorem abel (n : ℕ) (W x : ℕ → ℝ) :
    ∑ i ∈ range n, W i * x i =
      W (n-1) * pref x n - ∑ i ∈ range (n-1), (W (i+1)-W i)*pref x (i+1) := by
  simpa only [smul_eq_mul, pref] using Finset.sum_range_by_parts W x n

theorem product_variation (f g : ℕ → ℝ) (N : ℕ) (L : ℝ)
    (hf : ∀ i ≤ N, 0 ≤ f i ∧ f i ≤ L)
    (hg : ∀ i ≤ N, 0 ≤ g i ∧ g i ≤ L)
    (up : ∀ i < N, f i ≤ f (i+1)) (down : ∀ i < N, g (i+1) ≤ g i) :
    |f N * g N| + ∑ i ∈ range N, |f (i+1)*g (i+1) - f i*g i| ≤ 3*L^2 := by
  have hL := (hf 0 (by omega)).1.trans (hf 0 (by omega)).2
  have h : ∑ i ∈ range N, |f (i+1)*g (i+1) - f i*g i| ≤
      ∑ i ∈ range N, ((f (i+1)-f i)*L + (g i - g (i+1))*L) := by
    apply sum_le_sum
    intro i hi
    have hx := mem_range.mp hi
    rw [show f (i+1)*g (i+1) - f i*g i =
       (f (i+1)-f i)*g (i+1) - (g i - g (i+1))*f i by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (up i hx)) (hg _ hx).1),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (down i hx)) (hf i hx.le).1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hg _ hx).2 (sub_nonneg.mpr (up i hx)))
      (mul_le_mul_of_nonneg_left (hf i hx.le).2 (sub_nonneg.mpr (down i hx)))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_range_sub] at h
  have htel : ∑ i ∈ range N, (g i - g (i+1)) = g 0 - g N := by
    simpa only [neg_sub, ← Finset.sum_neg_distrib] using congrArg Neg.neg (sum_range_sub g N)
  rw [htel] at h
  rw [abs_of_nonneg (mul_nonneg (hf N le_rfl).1 (hg N le_rfl).1)]
  have ha := mul_le_mul (hf N le_rfl).2 (hg N le_rfl).2 (hg N le_rfl).1 hL
  have hb := mul_le_mul_of_nonneg_right (show f N - f 0 ≤ L by
    linarith [(hf N le_rfl).2, (hf 0 (by omega)).1]) hL
  have hc := mul_le_mul_of_nonneg_right (show g 0 - g N ≤ L by
    linarith [(hg N le_rfl).1, (hg 0 (by omega)).2]) hL
  linarith

theorem abel_bound {n : ℕ} (W x : ℕ → ℝ) {B V : ℝ}
    (hp : ∀ k ≤ n, |pref x k| ≤ B)
    (hv : |W (n-1)| + ∑ i ∈ range (n-1), |W (i+1)-W i| ≤ V) :
    |∑ i ∈ range n, W i * x i| ≤ V * B := by
  rw [abel]
  have hB := (abs_nonneg _).trans (hp n le_rfl)
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv hB))
  rw [add_mul, sum_mul, abs_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (hp _ le_rfl) (abs_nonneg _))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hp _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)

/-- Only the aggregate signed prefix is needed. -/
theorem aggregate_bound (Q : Finset ℕ) (w : ℕ → ℝ) (x R : ℕ → ℕ → ℝ)
    {k : ℕ} {U V : ℝ} (hw : ∀ q ∈ Q, |w q| ≤ 1)
    (hP : ∑ q ∈ Q, |pref (x q) k - pref (R q) k| ≤ U)
    (hR : ∑ q ∈ Q, |pref (R q) k| ≤ V) :
    |pref (fun i => ∑ q ∈ Q, w q * x q i) k| ≤ U+V := by
  unfold pref
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add hP hR))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [← mul_sum, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hw q hq)).trans ?_
  simpa only [sub_add_cancel, pref] using
    abs_add_le (pref (x q) k - pref (R q) k) (pref (R q) k)
end MX
