import Gamma27
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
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

def angZ (t : ℂ) (x : ℝ) := (Real.sin x:ℂ)^(2*t)
def prefZ (y : ℝ) (t : ℂ) :=
  (↑(Real.sqrt π):ℂ) * (((4*π*y:ℝ):ℂ)/2)^t / Complex.Gamma (1/2+t)
def angTerm (t : ℂ) (n : ℕ) (x : ℝ) := (Real.cos x:ℂ)^(2*n) * angZ t x
def coeffP (z : ℂ) (n : ℕ) : ℂ := (-1)^n * z^(2*n) / ↑(2*n).factorial
theorem angular_int (t : ℂ) (ht : 0 ≤ t.re) (n : ℕ) :
    IntegrableOn (angTerm t n) (Set.Ioo 0 π) ∧
      (∫ x in Set.Ioo 0 π, ‖angTerm t n x‖) ≤ π := by
  have hc : ContinuousOn (angZ t) (Set.Ioo 0 π) := by
    apply ContinuousOn.cpow (by fun_prop) continuousOn_const
    intro x h
    exact Or.inl (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
  have ha : ContinuousOn (angTerm t n) (Set.Ioo 0 π) :=
    (show Continuous (fun x => (Real.cos x:ℂ)^(2*n)) by fun_prop).continuousOn.mul hc
  have ub : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 π), ‖angTerm t n x‖ ≤ (1:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [angTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,angZ,
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
      (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le _)
      (Real.rpow_le_one (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le (Real.sin_le_one _)
        (by simp;linarith))
  have hb : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioo 0 π) := integrableOn_const (by simp)
  have hi := hb.mono' (ha.aestronglyMeasurable measurableSet_Ioo) ub
  exact ⟨hi,(integral_mono_ae hi.norm hb ub).trans (by simp [Real.volume_real_Ioo,Real.pi_pos.le])⟩

theorem cosine_sum (t : ℂ) (ht : 0 ≤ t.re) (z : ℝ) :
    (∫ x in Set.Ioo 0 π, (Real.cos (z*Real.cos x):ℂ)*angZ t x) =
      ∑' n, coeffP z n * ∫ x in Set.Ioo 0 π, angTerm t n x := by
  let F := fun n x => coeffP (z:ℂ) n * angTerm t n x
  have hs : Summable (fun n => ∫ x in Set.Ioo 0 π, ‖F n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      _ ((Complex.hasSum_cos (z:ℂ)).summable.norm.mul_right π)
    intro n
    simp only [F,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (angular_int t ht n).2 (norm_nonneg _)
  have hh := integral_tsum_of_summable_integral_norm (F:=F)
    (fun n => (angular_int t ht n).1.const_mul _) hs
  simp only [F,integral_const_mul] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards with x
  have h := (Complex.hasSum_cos ((z:ℂ)*(Real.cos x:ℂ))).mul_right (angZ t x)
  rw [Complex.ofReal_cos,Complex.ofReal_mul,← h.tsum_eq]
  apply tsum_congr
  intro i
  simp only [coeffP,angTerm,mul_pow]
  ring

end Spec

end Estimate
end MX19
