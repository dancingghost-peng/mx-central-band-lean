import Mode94
import Mathlib.Analysis.PSeries
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

theorem cf_bound (hd : 0 < d) (k : ℤ) (u : ℝ → ℂ) :
    ‖cf d k u‖ ≤ ∫ x in (0:ℝ)..d, ‖u x‖ := by
  unfold cf
  refine (intervalIntegral.norm_integral_le_integral_norm hd.le).trans ?_
  simp only [norm_mul,toneN,one_mul,le_refl]

theorem divide_freq (hd : 0 < d) (hk : k ≠ 0) (A : ℝ) :
    A / freq d k ^ 2 = (A * d^2 / (2*π)^2) * (1/(k:ℝ)^2) := by
  have p : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  unfold freq
  field_simp


theorem summable_row (e : Eigen37 l f) (hd : 0 < d) (hy : 0 < y)
    (p : Function.Periodic (fun x => plane40 f (pt40 x y)) d)
    (z : (∫ x in (0:ℝ)..d, plane40 f (pt40 x y)) = 0) :
    Summable (fun k : ℤ => ‖coeff d k (plane40 f) y‖) := by
  let A := ∫ x in (0:ℝ)..d, ‖pdd40 1 f (pt40 x y)‖
  have s := (Real.summable_one_div_int_pow.mpr (show 1<(2:ℕ) by decide)).mul_left
    (A * d^2 / (2*π)^2)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ s
  intro k
  by_cases h : k = 0
  · subst k
    simp [coeff,cf,tone,freq,z]
  rw [←divide_freq hd h]
  have r : (k:ℝ) ≠ 0 := by exact_mod_cast h
  have a : freq d k ≠ 0 := by unfold freq;exact div_ne_zero (mul_ne_zero r (by positivity)) hd.ne'
  apply (le_div_iff₀ (sq_pos_of_ne_zero a)).mpr
  have b : ‖coeff d k (pdd40 1 f) y‖ ≤ A := cf_bound hd k _
  rw [dxx e hd k hy p,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  rwa [mul_comm]
end MX94
