import Twist45
import Mathlib.Analysis.MellinInversion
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open MX18
def expo46 (s : ℂ) (u : ℝ) := Complex.exp (-s*u)
def lap46 (p : Test) (s : ℂ) := ∫ u : ℝ, expo46 s u * p.f u
theorem logMellin46 (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ u : ℝ, expo46 s u * f (Real.exp (-u)) := by
  rw [mellin_eq_fourier,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with u
  simp only [Real.inner_apply,smul_eq_mul,Complex.real_smul,expo46]
  rw [Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  conv_rhs => rw [← Complex.re_add_im s]
  have h := Real.pi_pos.ne'
  have z : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  field_simp
  ring

theorem lapDiff46 (p : Test) (s : ℂ) : lap46 p.diff s = s * lap46 p s := by
  have a : Continuous (expo46 s) := by unfold expo46; fun_prop
  have b : Continuous (fun u : ℝ => -s * expo46 s u) := by fun_prop
  have d (x : ℝ) : HasDerivAt (expo46 s) (-s * expo46 s x) x := by
    unfold expo46
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp (x:=x))
  have e (x : ℝ) : HasDerivAt p.f (p.diff.f x) x :=
    (p.sm.differentiable (by simp) x).hasDerivAt
  have l := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => d x) (fun x _ => e x)
    ((a.mul p.diff.sm.continuous).integrable_of_hasCompactSupport p.diff.cp.mul_left)
    ((b.mul p.sm.continuous).integrable_of_hasCompactSupport p.cp.mul_left)
    ((a.mul p.sm.continuous).integrable_of_hasCompactSupport p.cp.mul_left)
  unfold lap46
  rw [l]
  simp_rw [mul_assoc (-s),integral_const_mul,neg_mul,neg_neg]

end Spec
end Estimate
end MX19
