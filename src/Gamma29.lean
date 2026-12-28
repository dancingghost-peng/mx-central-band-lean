import Both29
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

theorem G29_pos : 0 < G29 := mul_pos edge_pos (Real.exp_pos _)

theorem level_exp (x t : ℝ) :
    Real.exp (level29 x t) = cap t^(x-1/2)*Real.exp (-expo t) := by
  rw [level29,sub_eq_add_neg ((x-1/2)*_),Real.exp_add,Real.rpow_def_of_pos (cap_pos _),mul_comm (x-1/2)]

theorem level_inv (x t : ℝ) :
    Real.exp (-level29 x t) = cap t^(-(x-1/2))*Real.exp (expo t) := by
  rw [Real.exp_neg,level_exp,Real.rpow_neg (cap_pos _).le,mul_inv,← Real.exp_neg,neg_neg]

theorem gamma_box {z : ℂ} (hz : z ∈ box29) :
    ‖Complex.Gamma z‖ ≤ G29*cap z.im^(z.re-1/2)*Real.exp (-expo z.im) ∧
    ‖(Complex.Gamma z)⁻¹‖ ≤ G29*cap z.im^(-(z.re-1/2))*Real.exp (expo z.im) := by
  obtain ⟨a,b⟩ := box_price hz
  rw [level_exp,← mul_assoc] at a
  rw [level_inv,← mul_assoc] at b
  exact ⟨a,b⟩

theorem gamma_twosided {z : ℂ} (hz : z ∈ box29) :
    G29⁻¹ * (cap z.im^(z.re-1/2)*Real.exp (-expo z.im)) ≤ ‖Complex.Gamma z‖ ∧
    ‖Complex.Gamma z‖ ≤ G29 * (cap z.im^(z.re-1/2)*Real.exp (-expo z.im)) := by
  obtain ⟨a,b⟩ := box_price hz
  rw [← level_exp]
  have hp := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz.1))
  rw [norm_inv,Real.exp_neg,← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hp (Real.exp_pos _),
    one_mul] at b
  exact ⟨(inv_mul_le_iff₀ G29_pos).mpr b,a⟩

theorem gamma_strip29 : GammaStrip G29 := by
  have h (z : ℂ) (hz : z.re ∈ Set.Icc (6:ℝ) 15) : z ∈ box29 := by
    obtain ⟨a,b⟩ := hz
    constructor <;> linarith
  exact ⟨G29_pos.le,fun z hz => (gamma_box (h z hz)).1,fun z hz => (gamma_box (h z hz)).2⟩

theorem stirling29 : Stirling (enlarged G29) := gamma_strip29.build

end Spec

end Estimate
end MX19
