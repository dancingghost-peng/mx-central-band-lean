import Prime45
import Mellin45
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

variable {a : ℕ → ℂ} {w : ℝ → ℝ}

/-- A single contour formula on the fixed incomplete L-function.
The line can be arbitrarily close to 1. Put c = 0 if no pole occurs. -/
structure Ordinary45 (a : ℕ → ℂ) (w : ℝ → ℝ) where
  c : ℂ
  τ : ℝ
  σ : ℝ
  strip : 0 ≤ σ ∧ σ < 1
  V : ℝ → ℂ
  integrable : Integrable V
  support : ∀ x : ℝ, 4 < x → w x = 0
  contour : ∀ Y : ℝ, 1/2 ≤ Y → ∀ M : ℕ, Y ≤ M →
    smoothed45 a w Y M =
      c * Y * wave45 Y τ + ((Y^σ:ℝ):ℂ) * ∫ t : ℝ, V t * wave45 Y t

theorem ordinaryScale45 {Y σ : ℝ} (h : 1/2 ≤ Y) (u : 0 ≤ σ) (v : σ < 1) :
    Y^σ ≤ 2*Y := by
  rcases le_total Y 1 with t|t
  · exact (Real.rpow_le_one (by linarith : 0 ≤ Y) t u).trans (by linarith)
  have a := Real.rpow_le_rpow_of_exponent_le t v.le
  rw [Real.rpow_one] at a
  linarith

def Ordinary45.shift (S : Ordinary45 a w) : Shift45 a w where
  pole Y := S.c * Y * wave45 Y S.τ
  rem Y := ((Y^S.σ:ℝ):ℂ) * ∫ t : ℝ, S.V t * wave45 Y t
  C := ‖S.c‖ + 2*(∫ t, ‖S.V t‖) + 1
  pos := by
    have t : 0 ≤ ∫ t, ‖S.V t‖ := integral_nonneg (fun _ => norm_nonneg _)
    positivity
  support := S.support
  move := S.contour
  simple := by
    intro Y h
    have y : 0 ≤ Y := by linarith
    rw [norm_mul,waveNorm45,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg y]
    exact mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ ∫ t, ‖S.V t‖ from integral_nonneg (fun _ => norm_nonneg _)]) y
  line := by
    intro Y h
    have y : 0 ≤ Y := by linarith
    have t : 0 ≤ ∫ t, ‖S.V t‖ := integral_nonneg (fun _ => norm_nonneg _)
    have r : ‖∫ t : ℝ, S.V t * wave45 Y t‖ ≤ ∫ t, ‖S.V t‖ := by
      simpa only [norm_mul,waveNorm45,mul_one] using
        norm_integral_le_integral_norm (fun t : ℝ => S.V t * wave45 Y t)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg y _)]
    refine (mul_le_mul (ordinaryScale45 h S.strip.1 S.strip.2) r (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [mul_nonneg (norm_nonneg S.c) y]

end Spec
end Estimate
end MX19
