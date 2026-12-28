import Fold28
import MShift28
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

theorem recip_reflection {z : ℂ} (h : 0 < z.re) :
    (Complex.Gamma (1-z))⁻¹ = Complex.Gamma z * Complex.sin (π*z) / π := by
  have e := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub z)
  rw [mul_inv,inv_div] at e
  rw [mul_div_assoc,← e,← mul_assoc,mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos h),one_mul]

theorem difffac {s : ℂ} (h : 0 < s.re) (u : ℝ) :
    facM s u - facM s (-u) =
      maassSymbol 1 u s * (Real.sinh (π*u):ℂ) / (π:ℂ)^2 := by
  let p := s/2+Complex.I*u
  let m := s/2-Complex.I*u
  have hp : 0 < p.re := by simp [p];linarith
  have hm : 0 < m.re := by simp [m];linarith
  have ep : Complex.sin (π*p) = Complex.sin (π*s/2)*↑(Real.cosh (π*u)) +
      Complex.cos (π*s/2)*(Complex.I*↑(Real.sinh (π*u))) := by
    rw [show (π:ℂ)*p=π*s/2+↑(π*u:ℝ)*Complex.I by unfold p;push_cast;ring,
      Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,Complex.ofReal_cosh,Complex.ofReal_sinh]
    ring
  have em : Complex.sin (π*m) = Complex.sin (π*s/2)*↑(Real.cosh (π*u)) -
      Complex.cos (π*s/2)*(Complex.I*↑(Real.sinh (π*u))) := by
    rw [show (π:ℂ)*m=π*s/2-↑(π*u:ℝ)*Complex.I by unfold m;push_cast;ring,
      Complex.sin_sub,Complex.cos_mul_I,Complex.sin_mul_I,Complex.ofReal_cosh,Complex.ofReal_sinh]
    ring
  rw [facM,facM,show s/2+Complex.I*(-(u:ℂ))=m by unfold m;ring,
    show 1-s/2+Complex.I*(-(u:ℂ))=1-p by unfold p;ring,
    show 1-s/2+Complex.I*(u:ℂ)=1-m by unfold m;ring,
    recip_reflection hp,recip_reflection hm,ep,em,outer,maassSymbol,scalar,if_pos rfl]
  unfold p m
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring_nf
  simp only [Complex.I_sq];ring

theorem raw_pair {s : ℂ} (h : 0 < s.re) (T u : ℝ) :
    (rawM T s u + rawM T s (-u))/2 = maassSymbol 1 u s * ↑(MX18.density T u) := by
  have ev : (testT T (-u):ℂ)=(testT T u:ℂ) := by rw [← hk_real,← hk_real,Complex.ofReal_neg,hk_even]
  rw [rawM,rawM,base_real,base_real,ev,mul_neg,Real.cosh_neg]
  have eq := difffac h u
  rw [MX18.density,Real.tanh_eq_sinh_div_cosh,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [Complex.ofReal_neg]
  simp only [div_eq_mul_inv] at eq ⊢
  linear_combination (↑(Real.cosh (π*u)):ℂ)⁻¹ * ↑(testT T u) * ↑u * (2:ℂ)⁻¹ * eq

end Spec

end Estimate
end MX19
