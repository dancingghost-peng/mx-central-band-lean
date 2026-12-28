import Mon46
import Decay46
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
def absc46 (σ : ℝ) (z : ℂ) : ℂ := σ - z*Complex.I
def norm46 : ℂ := ((1 / (2*Real.pi):ℝ):ℂ)
def edge46 (w : ℝ → ℝ) (L : ℂ → ℂ) (x σ : ℝ) (z : ℂ) :=
  norm46 * (mellin (g46 w) (absc46 σ z) * L (absc46 σ z)) * mon46 x (absc46 σ z)

theorem realLine46 (σ t : ℝ) : (absc46 σ t).re = σ := by simp [absc46]
theorem negLine46 (σ t : ℝ) : (absc46 σ t).im = -t := by simp [absc46]
theorem rightTransform46 (W : Window46 w) (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ, norm46 * mellin (g46 w) (absc46 2 t) * mon46 x (-(absc46 2 t))) = g46 w x := by
  have e := mellinInv_mellin_eq 2 (g46 w) hx (W.mellin _).1 (vertical46 W 2)
    (W.sm.continuous.continuousAt)
  rw [← e,mellinInv,Complex.real_smul,← integral_const_mul]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with t
  rw [monCpow46 hx]
  simp [norm46,absc46,smul_eq_mul]
  ring

def arrow46 (w : ℝ → ℝ) (a : ℕ → ℂ) (χ : Char45 q) (N b : ℕ) (t : ℝ) :=
  norm46 * (mellin (g46 w) (absc46 2 t) * Lterm46 a χ (absc46 2 t) b) * mon46 N (absc46 2 t)

variable [Fact q.Prime]
theorem arrowValue46 (W : Window46 w) (χ : Char45 q) (a : ℕ → ℂ) (hn : 0 < N) (b : ℕ) :
    (∫ t : ℝ, arrow46 w a χ N b t) = χ (b:ZMod q) * (g46 w (b/(N:ℝ)) * a b) := by
  by_cases e : b = 0
  · simp [e,arrow46,Lterm46,MulChar.map_zero]
  have t : 0 < (b:ℝ) := by positivity
  rw [← rightTransform46 W _ (by positivity),← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [arrow46,Lterm46,div_eq_mul_inv,monTimes46 t (by positivity),monInverse46,neg_neg]
  ring

end Spec
end Estimate
end MX19
