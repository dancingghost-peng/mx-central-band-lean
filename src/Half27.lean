import Cos27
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

theorem gamma_nat_half (n : ℕ) :
    Complex.Gamma ((n:ℂ)+1/2) * (4^n*(n.factorial:ℂ)) =
      (Real.sqrt π:ℂ) * ((2*n).factorial:ℂ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,
      mul_zero]
    simpa using (Complex.Gamma_ofReal (1/2)).trans (congrArg Complex.ofReal Real.Gamma_one_half_eq)
  | succ n ih =>
    have ho : ((n:ℂ)+1/2) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      have := Nat.cast_nonneg (α:=ℝ) n
      linarith
    rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n),Nat.factorial_succ n,Nat.cast_add,Nat.cast_one,
      show (n:ℂ)+1+1/2=(n+1/2)+1 by ring,Complex.Gamma_add_one _ ho,pow_succ]
    push_cast
    linear_combination ((2*(n:ℂ)+2)*(2*n+1))*ih

theorem beta_term (t : ℂ) (ht : 0 ≤ t.re) (y : ℝ) (n : ℕ) :
    prefZ y t / π * (coeffP (↑(4*π*y:ℝ)) n *
      Complex.betaIntegral ((n:ℂ)+1/2) (1/2+t)) =
    (((4*π*y:ℝ):ℂ)/2)^t * jTerm (t) (4*π*y) n := by
  have ha : 0 < ((n:ℂ)+1/2).re := by simp;positivity
  have hb : 0 < (1/2+t).re := by norm_num;linarith
  have b := Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb
  rw [show (n:ℂ)+1/2+(1/2+t) = (n:ℂ)+1+t by ring] at b
  have hc : 0 < ((n:ℂ)+1+t).re := by simp;positivity
  have hz := Complex.Gamma_ne_zero_of_re_pos hc
  have hv := Complex.Gamma_ne_zero_of_re_pos hb
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he : (Real.sqrt π:ℂ)^2 = π := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
  have hd : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd' : ((2*n).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h := gamma_nat_half n
  rw [show Complex.betaIntegral ((n:ℂ)+1/2) (1/2+t) = _ from (eq_div_iff hz).mpr
      ((mul_comm _ _).trans b.symm),
    show Complex.Gamma ((n:ℂ)+1/2) = _ from (eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)) hd)).mpr h]
  unfold prefZ coeffP jTerm
  have uv (x : ℂ) : (-(x/2)^2)^n = (-1)^n * x^(2*n)/4^n := by
    rw [neg_pow,← pow_mul,div_pow,show (2:ℂ)^(2*n) = 4^n by rw [pow_mul];norm_num]
    ring
  rw [uv]
  field_simp
  rw [he]
  have hne : Complex.Gamma ((1+2*t)/2) ≠ 0 := by
    rw [show (1+2*t)/2 = 1/2+t by ring];exact hv
  field_simp

end Spec

end Estimate
end MX19
