import Source27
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
structure GammaStrip (K : ℝ) : Prop where
  nn : 0 ≤ K
  upper : ∀ z : ℂ, z.re ∈ Set.Icc 6 15 →
    ‖Complex.Gamma z‖ ≤ K*cap z.im^(z.re-1/2)*Real.exp (-expo z.im)
  lower : ∀ z : ℂ, z.re ∈ Set.Icc 6 15 →
    ‖(Complex.Gamma z)⁻¹‖ ≤ K*cap z.im^(-(z.re-1/2))*Real.exp (expo z.im)

def enlarged (K : ℝ) := max K (2/Real.cos (π/8))

theorem tau_cos (v : ℝ) :
    (Complex.cosh (π*tau v)).re = Real.cosh (π*v)*Real.cos (π/8) := by
  have ht : ((π:ℂ)*tau v).im = π/8+↑(-5:ℤ)*(2*π) := by
    simp [tau,kappa];ring
  have hr : ((π:ℂ)*tau v).re = π*v := by simp [tau]
  rw [Complex.cosh,Complex.div_ofNat_re,Complex.add_re,Complex.exp_re,Complex.exp_re,
    Complex.neg_im,Complex.neg_re,Real.cos_neg,ht,hr,Real.cos_add_int_mul_two_pi,
    Real.cosh_eq]
  ring

theorem tau_price (K v : ℝ) : ‖(Complex.cosh (π*tau v))⁻¹‖ ≤ enlarged K*Real.exp (-(π*|v|)) := by
  have hc : 0 < Real.cos (π/8) := by
    have := Real.pi_pos
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  have hr := Complex.re_le_norm (Complex.cosh (π*tau v))
  rw [tau_cos] at hr
  have ht := Real.cosh_pos (π*v)
  have he : Real.exp (π*|v|) ≤ 2*Real.cosh (π*v) := by
    rw [show π*|v|=|π*v| by rw [abs_mul,abs_of_pos Real.pi_pos],
      ← Real.cosh_abs (π*v),Real.cosh_eq]
    linarith [Real.exp_pos (-|π*v|)]
  rw [norm_inv,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    inv_mul_eq_div]
  apply le_trans _ (le_max_right _ _)
  rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos ht hc) hr) hc]
  exact (mul_le_mul_of_nonneg_right he hc.le).trans (by rw [mul_assoc];gcongr)

theorem GammaStrip.build {K : ℝ} (h : GammaStrip K) : Stirling (enlarged K) := by
  have u : K ≤ enlarged K := le_max_left _ _
  refine ⟨h.nn.trans u,fun z hz => (h.upper z hz).trans ?_,
    fun z hz => (h.lower z hz).trans ?_,tau_price K⟩ <;>
    (have := cap_pos z.im; gcongr)

end Spec

end Estimate
end MX19
