import Gamma27
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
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

def betaFn (s t : ℂ) (x : ℝ) := (x:ℂ)^(s-1)*(1-(x:ℂ))^(t-1)
def betaCost (d : ℝ) := ∫ x : ℝ in (0:ℝ)..1, ‖betaFn d d x‖

theorem beta_mono {d : ℝ} (hd : 0 < d) {s t : ℂ} (h : d ≤ s.re) (e : d ≤ t.re) :
    ‖Complex.betaIntegral s t‖ ≤ betaCost d := by
  have p : 0 < (d:ℂ).re := hd
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ) ≤ 1)
    _ (Complex.betaIntegral_convergent p p).norm
  have hz : ∀ᵐ x : ℝ, x ≠ 1 := by rw [ae_iff];simp
  filter_upwards [hz] with x hx
  intro hI
  have h0 := hI.1
  have h1 : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne hI.2 hx)
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos h0,Complex.norm_cpow_eq_rpow_re_of_pos h1,
    Complex.norm_cpow_eq_rpow_re_of_pos h0,Complex.norm_cpow_eq_rpow_re_of_pos h1]
  apply mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h0 hI.2 _)
    (Real.rpow_le_rpow_of_exponent_ge h1 (by linarith) _) (by positivity) (by positivity)
  all_goals simp only [Complex.sub_re,Complex.ofReal_re];linarith

theorem uniform_ratio {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (b : ℝ), d ≤ z.re → d ≤ b → b ≤ 1 →
      ‖Complex.Gamma z‖ ≤ C*‖Complex.Gamma (z+b)‖ := by
  have h : ContinuousOn (fun b : ℝ => (Complex.Gamma b)⁻¹) (Icc d 1) := by
    intro x hx
    have hp : 0 < (x:ℂ).re := hd.trans_le hx.1
    have hc := Complex.continuousAt_Gamma (x:ℂ) (fun m hm => by rw [hm] at hp; simp at hp;exact (Nat.cast_nonneg m).not_gt hp)
    exact ((hc.comp Complex.continuous_ofReal.continuousAt).inv₀
      (Complex.Gamma_ne_zero_of_re_pos hp)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨max 0 (betaCost d * K),le_max_left ..,?_⟩
  intro z b hz hb hb'
  have hp : 0 < (b:ℂ).re := hd.trans_le hb
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral (hd.trans_le hz) hp
  have he' : Complex.Gamma z = Complex.Gamma (z+b)*Complex.betaIntegral z b*(Complex.Gamma b)⁻¹ := by
    rw [← he,mul_inv_cancel_right₀ (Complex.Gamma_ne_zero_of_re_pos hp)]
  rw [he',norm_mul,norm_mul,mul_assoc,mul_comm ‖Complex.Gamma _‖]
  have hm := beta_mono hd hz (show d ≤ (b:ℂ).re from hb)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hm (hK b ⟨hb,hb'⟩) (norm_nonneg _)
    ((norm_nonneg _).trans hm)).trans (le_max_right ..)) (norm_nonneg _)

end Spec

end Estimate
end MX19
