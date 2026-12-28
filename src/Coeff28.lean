import Lap28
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

def jOrder (ν : ℂ) (n : ℕ) := (n:ℂ)+1+ν
def jConst (ν : ℂ) (n : ℕ) := (-1:ℂ)^n / ((n.factorial:ℂ) * Complex.Gamma (jOrder ν n))
def jScaled (ν : ℂ) (x : ℝ) := ∑' n : ℕ, jConst ν n * pl x (jOrder ν n-1)
theorem jScaled_meas (ν : ℂ) : Measurable (jScaled ν) := by
  apply Measurable.tsum
  intro n;unfold pl;fun_prop
theorem jo_re {ν : ℂ} (hν : ν.re = 0) (n : ℕ) :
    (jOrder ν n).re = (n:ℝ)+1 := by simp [jOrder,hν]
theorem jo_pos {ν : ℂ} (hν : ν.re = 0) (n : ℕ) : 0 < (jOrder ν n).re := by
  rw [jo_re hν];positivity
theorem jo_lower {ν : ℂ} (hν : ν.re = 0) (n : ℕ) :
    n.factorial * ‖Complex.Gamma (1+ν)‖ ≤ ‖Complex.Gamma (jOrder ν n)‖ := by
  induction n with
  | zero => simp [jOrder]
  | succ n ih =>
    have h : (n:ℝ)+1 ≤ ‖jOrder ν n‖ := (jo_re hν n).symm.le.trans (Complex.re_le_norm _)
    have hne : jOrder ν n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)
    rw [show jOrder ν (n+1) = jOrder ν n + 1 by unfold jOrder;push_cast;ring,
      Complex.Gamma_add_one _ hne,norm_mul,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,mul_assoc]
    exact mul_le_mul h ih (by positivity) (norm_nonneg _)

end Spec

end Estimate
end MX19
