import Drappeau26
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

def vol (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1+1/(p:ℝ))
theorem vol_one (n : ℕ) : 1 ≤ vol n :=
  one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
theorem vol_le {q N : ℕ} (hn : N ≠ 0) (d : q ∣ N) : vol q ≤ vol N := by
  apply prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono d hn) (fun i _ => by positivity)
  intro p _ _
  exact le_add_of_nonneg_right (by positivity)

def ratio (q R : ℕ) := vol q / ((R:ℝ)*vol (q*R))
theorem ratio_nn (q R : ℕ) : 0 ≤ ratio q R := by
  have := vol_one q
  have := vol_one (q*R)
  unfold ratio
  positivity
theorem ratio_le {q R : ℕ} (hq : 0 < q) (hr : 0 < R) :
    ratio q R ≤ 1 / (R:ℝ) := by
  have h := vol_one (q*R)
  rw [ratio,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (R:ℝ)]
  exact mul_le_mul_of_nonneg_right (vol_le (Nat.mul_pos hq hr).ne' (dvd_mul_right q R))
    (by positivity)

/-- xi is sqrt(M/b) times the BM oldvector coefficient. -/
def oldCoeff (q R M : ℕ) (xi : ℕ → ℕ → ℂ) (i b : ℕ) : ℂ :=
  ((Real.sqrt (ratio q R)*b/Real.sqrt M : ℝ):ℂ)*xi i b

theorem scale_old (q R M : ℕ) (xi : ℕ → ℕ → ℂ) (i b : ℕ) :
    ‖oldCoeff q R M xi i b‖^2 = ratio q R*((b:ℝ)^2/M)*‖xi i b‖^2 := by
  rw [oldCoeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    mul_pow,Real.sq_sqrt (ratio_nn q R),Real.sq_sqrt (by positivity),mul_div_assoc]

variable {q R M : ℕ} {C : ℝ}
structure OldVector (f : Forms q) (R M : ℕ) (C : ℝ) where
  xi : ℕ → ℕ → ℂ
  nn : 0 ≤ C
  bm : ∀ i ∈ f.I, ∀ b ∈ M.divisors,
    ‖xi i b‖ ≤ C*((M:ℝ)/b)^(7/64:ℝ)

theorem OldVector.bound {f : Forms q} (a : OldVector f R M C)
    (hq : 0 < q) (hr : 0 < R) (hd : M ∣ R) :
    Old f.I M R C (oldCoeff q R M a.xi) := by
  apply old_from_factors (ξ:=a.xi) hr hd a.nn (ratio_le hq hr)
    (fun i _ b _ => scale_old q R M _ i b)
  intro i hi b hb
  apply (pow_le_pow_left₀ (norm_nonneg _) (a.bm i hi b hb) 2).trans
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show (7/64:ℝ)*(↑(2:ℕ))=7/32 by norm_num]

end Spec

end Estimate
end MX19
