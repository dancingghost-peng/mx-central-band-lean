import Equation26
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

open scoped SchwartzMap
def tilt (a : ℝ) (g : ℝ → ℂ) (x : ℝ) := (Real.exp (a*x):ℂ)*g x
def lineFee : ℝ := ∫ t : ℝ, (1+‖t‖)^(-(4:ℝ))
theorem line_nn : 0 ≤ lineFee := integral_nonneg fun _ => by positivity

theorem duality (a : ℝ) (g : ℝ → ℂ) (hi : Integrable (tilt a g)) (p : Test) :
    pair p.f g = ∫ t, 𝓕 (tilt a g) t * 𝓕⁻ (p.scale (-a)).f t := by
  let q := p.scale (-a)
  have hf : Integrable (𝓕 q.f) := (𝓕 q.sch).integrable
  have hu : Integrable (𝓕⁻ q.f) := by
    rw [show 𝓕⁻ q.f = fun w => 𝓕 q.f (-w) by funext w; rw [Real.fourierInv_eq_fourier_neg]]
    exact hf.comp_neg
  rw [exchange hi hu]
  unfold pair
  apply integral_congr_ae
  filter_upwards with x
  rw [q.int.fourier_fourierInv_eq hf q.sm.continuous.continuousAt]
  unfold q Test.scale tilt
  simp only [neg_mul,Real.exp_neg,Complex.ofReal_inv]
  have hn : (Real.exp (a*x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp

theorem dual_price {a C : ℝ} {g : ℝ → ℂ} (hi : Integrable (tilt a g))
    (hb : ∀ t, ‖𝓕 (tilt a g) t‖ ≤ C) (p : Test) :
    ‖pair p.f g‖ ≤ C*sobCost (p.scale (-a)).sch 4*lineFee := by
  rw [duality a g hi]
  let P := (p.scale (-a)).sch
  have h₁ := integrable_one_add_norm (E:=ℝ) (r:=4) (μ:=volume) (by norm_num)
  rw [lineFee,← integral_const_mul]
  apply norm_integral_le_of_norm_le (h₁.const_mul _)
  filter_upwards with w
  have hd := smooth_decay P 4 (-w)
  rw [norm_neg,SchwartzMap.fourier_coe] at hd
  rw [norm_mul,Real.fourierInv_eq_fourier_neg]
  apply (mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hb w))
  rw [Real.rpow_neg (by positivity),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hd

end Spec

end Estimate
end MX19
