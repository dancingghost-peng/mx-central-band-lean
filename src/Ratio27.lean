import Beta27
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

def Ratio (d C : ℝ) : Prop :=
  ∀ (z : ℂ) (b : ℝ), d ≤ z.re → d ≤ b → b ≤ 1 →
      ‖Complex.Gamma z‖ ≤ C*‖Complex.Gamma (z+b)‖

theorem half (z : ℂ) (e : z.re = 1/2) :
    ‖Complex.Gamma z‖^2 * Real.cosh (π*z.im) = π := by
  have h := gamma_P (z.im/2)
  rw [show 1/2+orderP (z.im/2) = z by
        apply Complex.ext <;> simp [orderP] <;> linarith,
    show 2*(π*(z.im/2))=π*z.im by ring] at h
  exact (eq_div_iff (Real.cosh_pos _).ne').mp h

theorem gamma_price {d C : ℝ} (r : Ratio d C) (hd : 0 < d) {z : ℂ}
    (lo : d ≤ z.re) (hi : z.re ≤ 1/2-d) :
    ‖Complex.Gamma z‖^2 * Real.cosh (π*z.im) ≤ C^2*π := by
  let b := 1/2-z.re
  have h := r z b lo (by unfold b;linarith) (by unfold b;linarith)
  have he := half (z+b) (by simp [b])
  rw [Complex.add_im,Complex.ofReal_im,add_zero] at he
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Real.cosh_pos _).le).trans
  rw [mul_pow,mul_assoc,he]

theorem ch_bound (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh,Real.cosh_eq,norm_div]
  simpa only [Complex.norm_exp,Complex.neg_re,Complex.norm_ofNat] using
    div_le_div_of_nonneg_right (norm_add_le (Complex.exp z) (Complex.exp (-z)))
      (by norm_num : (0:ℝ) ≤ 2)

theorem bridge_cosh (u v : ℝ) :
    Real.cosh u ^ 2 ≤ Real.cosh (u+v)*Real.cosh (u-v) := by
  rw [Real.cosh_add,Real.cosh_sub]
  have h := Real.cosh_sq_sub_sinh_sq
  have e : (Real.cosh u * Real.cosh v + Real.sinh u * Real.sinh v) *
       (Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v) =
       Real.cosh u ^ 2 + Real.sinh v ^ 2 := by
    linear_combination (Real.cosh u)^2*h v + (Real.sinh v)^2*h u
  rw [e];exact le_add_of_nonneg_right (sq_nonneg _)

theorem scalar_price (s v : ℂ) (sgn : ℤ) :
    ‖(if sgn=1 then Complex.cos (π*s/2) else Complex.cosh (π*v))‖^2 ≤
    Real.cosh (π*(s/2+Complex.I*v).im)*Real.cosh (π*(s/2-Complex.I*v).im) := by
  have l : π*(s/2+Complex.I*v).im = π*s.im/2 + π*v.re := by simp;ring
  have r : π*(s/2-Complex.I*v).im = π*s.im/2 - π*v.re := by simp;ring
  rw [l,r]
  split
  · rw [← Complex.cosh_mul_I]
    apply (pow_le_pow_left₀ (norm_nonneg _) (ch_bound _) 2).trans
    simp only [Complex.mul_I_re,Complex.div_ofNat_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Real.cosh_neg]
    exact bridge_cosh _ _
  · apply (pow_le_pow_left₀ (norm_nonneg _) (ch_bound _) 2).trans
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_comm (π*s.im/2),← Real.cosh_neg (π*s.im/2-π*v.re),neg_sub]
    exact bridge_cosh _ _

end Spec

end Estimate
end MX19
