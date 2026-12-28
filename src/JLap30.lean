import Base30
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

theorem jo30 {ν : ℂ} (hν : -1/2 ≤ ν.re) (n : ℕ) : 0 < (jOrder ν n).re := by
  simp [jOrder];linarith [(Nat.cast_nonneg (α:=ℝ) n)]
theorem jo_rec (ν : ℂ) (n : ℕ) : jOrder ν (n+1) = jOrder ν n + 1 := by
  unfold jOrder;push_cast;ring
theorem jo_ratio {ν : ℂ} (hν : -1/2 ≤ ν.re) (n : ℕ) :
    Real.Gamma (jOrder ν n).re / ‖Complex.Gamma (jOrder ν n)‖ ≤
      Real.Gamma (1+ν.re) / ‖Complex.Gamma (1+ν)‖ := by
  induction n with
  | zero => simp [jOrder]
  | succ n ih =>
    have hp := jo30 hν n
    have hn := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp)
    have hz := hp.trans_le (Complex.re_le_norm _)
    rw [jo_rec,Complex.Gamma_add_one _ (norm_pos_iff.mp hz),norm_mul,
      Complex.add_re,Complex.one_re,Real.Gamma_add_one hp.ne']
    apply le_trans _ ih
    rw [div_le_div_iff₀ (by positivity) hn]
    have hg := Real.Gamma_pos_of_pos hp
    calc
      _ ≤ ‖jOrder ν n‖ * Real.Gamma (jOrder ν n).re * ‖Complex.Gamma (jOrder ν n)‖ := by
        gcongr;exact Complex.re_le_norm _
      _ = _ := by ring
theorem jt_mass30 {ν : ℂ} (hν : -1/2 ≤ ν.re) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), ‖jtL ν b n x‖) ≤
    ((1/b)^(1+ν.re) * (Real.Gamma (1+ν.re) / ‖Complex.Gamma (1+ν)‖))*
      ((1/b)^n/(n.factorial:ℝ)) := by
  simp only [jtL,norm_mul]
  rw [integral_const_mul,lk_mass (jo30 hν n) hb,jConst,norm_div,norm_pow,norm_neg,norm_one,
    one_pow,norm_mul,Complex.norm_natCast,
    show (1/b)^(jOrder ν n).re = (1/b)^(1+ν.re)*(1/b)^n by
      rw [show (jOrder ν n).re = 1+ν.re+n by simp [jOrder];ring,
        Real.rpow_add (by positivity),Real.rpow_natCast]]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (jo_ratio hν n) (by positivity : 0 ≤ (1/b)^(1+ν.re)))
    (by positivity))
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv];ring)
theorem jt_value30 {ν : ℂ} (hν : -1/2 ≤ ν.re) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), jtL ν b n x) =
    pl b (-1-ν) * ((-↑(b⁻¹:ℝ):ℂ)^n / (n.factorial:ℂ)) := by
  have e : pl b (-jOrder ν n) = pl b (-1-ν) * ((↑(b⁻¹:ℝ)):ℂ)^n := by
    rw [Complex.ofReal_inv,inv_pow,← pl_nat hb,← pl_neg,pl_mul]
    unfold jOrder;congr 1;ring
  have hj := Complex.Gamma_ne_zero_of_re_pos (jo30 hν n)
  unfold jtL
  rw [integral_const_mul,lk_value (jo30 hν n) hb,e,jConst,neg_eq_neg_one_mul (↑(b⁻¹:ℝ):ℂ),mul_pow]
  field_simp


theorem lap_j30 {ν : ℂ} (hν : -1/2 ≤ ν.re) (α : ℂ) (b : ℝ) (hb : 0 < b) :
    (∫ x in Set.Ioi (0:ℝ), α * jScaled ν x * lx b x) =
    α * pl b (-1-ν) * lx 1 b⁻¹ := by
  have hi (n : ℕ) : IntegrableOn (jtL ν b n) (Set.Ioi 0) :=
    (lk_integral (jo30 hν n) hb).const_mul (jConst ν n)
  have hsum := Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
    (jt_mass30 hν hb) ((Real.summable_pow_div_factorial (1/b)).mul_left ((1/b)^(1+ν.re) * (Real.Gamma (1+ν.re) / ‖Complex.Gamma (1+ν)‖)))
  have eq (x : ℝ) : α * jScaled ν x * lx b x = α * ∑' n, jtL ν b n x := by
    rw [mul_assoc,jScaled,← tsum_mul_right]
    simp only [jtL,lk,mul_assoc]
  simp_rw [eq]
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [jt_value30 hν hb]
  rw [tsum_mul_left,← mul_assoc,lx,Complex.ofReal_one,one_mul,Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_eq_tsum_div]


end Spec

end Estimate
end MX19
