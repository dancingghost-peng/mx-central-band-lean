import Axis23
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

def L1 (m : ℂ → ℂ) := ∫ t, ‖row m height t‖
theorem kernel_small {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ} (h : MellinData H m C)
    {x c : ℕ} (hx : 0 < x) (hc : 0 < c) :
    ‖H (Real.log x+Real.log x-2*Real.log c)‖ ≤ ((x:ℝ)/c)^7 * L1 m := by
  let t := Real.log x+Real.log x-2*Real.log c
  have he : Real.exp (7/2*t) = ((x:ℝ)/c)^7 := by
    rw [show 7/2*t = ((7:ℕ):ℝ)*Real.log ((x:ℝ)/c) by
      rw [Real.log_div (by positivity) (by positivity)]; unfold t; push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [h.invert t,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.fourier_real_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp only [L1,Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,le_refl]

def gauss (T t : ℝ) := testT T t * |t| / (2*π^2)
def Jinput (A : ℝ) :=
  ∀ (y t : ℝ), 0 < y →
    ‖besselJ (2*Complex.I*t) (4*π*y)‖ ≤ A * Real.cosh (π*t)

theorem J_mul {A : ℝ} (j : Jinput A) (ha : 0 ≤ A) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖jPlus y t‖ * |Real.tanh (π*t)| ≤ π*(2*A) := by
  by_cases h : Real.sinh (π*t) = 0
  · simp [jPlus,h]; positivity
  have h' := j y (-t) hy
  have h₁ : ‖besselJ (2*Complex.I*t) (4*π*y) -
      besselJ (-2*Complex.I*t) (4*π*y)‖ ≤ 2*A*Real.cosh (π*t) := by
    apply (norm_sub_le ..).trans
    simp only [Complex.ofReal_neg,mul_neg,neg_mul,Real.cosh_neg] at h' ⊢
    linarith [j y t hy]
  have ht := Real.cosh_pos (π*t)
  rw [jPlus,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real,Real.norm_eq_abs,Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem test_nn (T t : ℝ) : 0 ≤ testT T t :=
  mul_nonneg (Real.exp_pos _).le (prod_nonneg fun j _ => by positivity)
theorem kernel_uniform {A T : ℝ} (j : Jinput A) (ha : 0 ≤ A)
    (hi : Integrable (gauss T)) (x : ℝ) :
    ‖logKernel T x‖ ≤ π*(2*A) * ∫ t, gauss T t := by
  rw [logKernel,kernelT,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with t
  have ht := test_nn T t
  change ‖jPlus (Real.exp (x/2)) t * (MX18.density T t:ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,MX18.density,abs_div,abs_mul,abs_mul,
    abs_of_nonneg ht,abs_of_pos (show 0 < 2*π^2 by positivity)]
  exact (le_of_eq (by unfold gauss;ring :
    _ = ‖jPlus (Real.exp (x/2)) t‖ * |Real.tanh (π*t)| * gauss T t)).trans
      (mul_le_mul_of_nonneg_right (J_mul j ha (Real.exp_pos _) t) (by unfold gauss;positivity))

end Estimate
end MX19
