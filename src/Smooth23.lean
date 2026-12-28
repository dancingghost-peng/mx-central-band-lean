import Seven19
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open scoped SchwartzMap RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All costs on the physical side. No Fourier estimate in the data. -/
def sob (f : 𝓢(E,ℂ)) (m : ℕ) :=
  (2:ℝ)^m * ∑ a ∈ range 1 ×ˢ range (m+1),
    ∫ x : E, ‖x‖ ^ a.1 * ‖iteratedFDeriv ℝ a.2 f x‖
theorem sob_decay (f : 𝓢(E,ℂ)) (m : ℕ) (w : E) :
    ‖w‖^m * ‖𝓕 f w‖ ≤ sob f m := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=⊤) (k:=0) (n:=m) (f.smooth ⊤)
    (fun a b _ _ => f.integrable_pow_mul_iteratedFDeriv volume a b) le_top le_top w
  simpa only [sob,SchwartzMap.fourier_coe,norm_iteratedFDeriv_zero,Nat.cast_zero,
    pow_zero,one_mul,mul_zero,zero_add] using h

def sobCost (f : 𝓢(E,ℂ)) (m : ℕ) := (2:ℝ)^m * max (sob f 0) (sob f m)
theorem smooth_decay (f : 𝓢(E,ℂ)) (m : ℕ) (w : E) :
    (1+‖w‖)^m * ‖𝓕 f w‖ ≤ sobCost f m := by
  rw [sobCost]
  rcases le_total ‖w‖ 1 with h|h
  · have hu := sob_decay f 0 w
    rw [pow_zero,one_mul] at hu
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖w‖ ≤ 2) m)
      (hu.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖w‖ ≤ 2*‖w‖) m) (norm_nonneg _)) ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sob_decay f m w).trans (le_max_right _ _)) (by positivity)

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : Plane := !₂[x,y]
def osc23 (a x : ℝ) : ℂ := (𝐞 (a*x):ℂ)
theorem plane_inv (f : 𝓢(Plane,ℂ)) (x y : ℝ) :
    f (pt x y) = ∫ w : Plane, 𝓕 f w * osc23 (w 0) x * osc23 (w 1) y := by
  have hi : Integrable (𝓕 (⇑f)) := (𝓕 f).integrable
  conv_lhs => rw [← f.integrable.fourierInv_fourier_eq hi f.continuous.continuousAt,
    Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards with w
  have he : ⟪w,pt x y⟫ = w 0*x+w 1*y := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,pt,mul_comm]
  rw [he,Circle.smul_def,smul_eq_mul,AddChar.map_add_eq_mul,Circle.coe_mul]
  simp only [osc23,SchwartzMap.fourier_coe]
  ring

def snow (w : Plane) := ((1+‖w‖)^3)⁻¹
theorem snow_int : Integrable snow := by
  have h := integrable_one_add_norm (E:=Plane) (μ:=volume) (r:=3) (by
    norm_num [Plane,finrank_euclideanSpace])
  change Integrable (fun w : Plane => ((1+‖w‖)^3)⁻¹)
  convert h using 1
  funext w
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]

theorem coord_le (w : Plane) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
end MX19
