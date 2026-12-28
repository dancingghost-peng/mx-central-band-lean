import JLap30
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

def PS (v z : ℂ) := ∑' n : ℕ, jConst v n * z^n

theorem jc_rec30 (v : ℂ) (n : ℕ) :
    ((n:ℂ)+1)*jConst v (n+1) = -jConst (v+1) n := by
  unfold jConst
  have he : jOrder v (n+1) = jOrder (v+1) n := by unfold jOrder;push_cast;ring
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [he,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem jc_rec31 {v : ℂ} (h : -1/2 ≤ v.re) (n : ℕ) :
    (n+1+v)*jConst (v+1) n = jConst v n := by
  have hn := norm_pos_iff.mp ((jo30 h n).trans_le (Complex.re_le_norm _))
  rw [jConst,jConst,show jOrder (v+1) n = jOrder v n+1 by unfold jOrder;ring,
    Complex.Gamma_add_one _ hn]
  change jOrder v n * _ = _
  field_simp

theorem inv_bound30 {v : ℂ} (h : -1/2 ≤ v.re) (n : ℕ) :
    ‖(Complex.Gamma (jOrder v n))⁻¹‖ ≤ 2^n*‖(Complex.Gamma (1+v))⁻¹‖ := by
  induction n with
  | zero => simp [jOrder]
  | succ n ih =>
    have a : 1/2 ≤ ‖jOrder v n‖ := le_trans (by simp [jOrder];linarith
      [(Nat.cast_nonneg (α:=ℝ) n)]) (Complex.re_le_norm _)
    have b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) a
    have c : ‖(jOrder v n)⁻¹‖ ≤ 2 := by rw [norm_inv,inv_le_iff_one_le_mul₀ b];linarith
    rw [jo_rec,Complex.Gamma_add_one _ (norm_pos_iff.mp b),mul_inv,norm_mul,pow_succ',mul_assoc]
    exact mul_le_mul c ih (norm_nonneg _) (by norm_num)

theorem jc_cost {v : ℂ} (h : -1/2 ≤ v.re) {M R : ℝ}
    (hv : ‖(Complex.Gamma (1+v))⁻¹‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖jConst v n * z^n‖ ≤ M*((2*R)^n/n.factorial) := by
  rw [jConst,div_eq_mul_inv,mul_inv,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow]
  have hp := (norm_nonneg _).trans hv
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    ((inv_bound30 h n).trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    (by positivity : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹)) (pow_le_pow_left₀ (norm_nonneg _) hz n)
    (by positivity) (by positivity)).trans
  rw [mul_pow];exact le_of_eq (by ring)

theorem ps_sum {v : ℂ} (h : -1/2 ≤ v.re) (z : ℂ) :
    Summable (fun n : ℕ => jConst v n * z^n) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (2*‖z‖)).mul_left _)
    (jc_cost h le_rfl le_rfl)

end Spec

end Estimate
end MX19
