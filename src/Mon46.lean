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
def mon46 (x : ℝ) (s : ℂ) := Complex.exp (s * (Real.log x:ℂ))

theorem monNorm46 (x : ℝ) (s : ℂ) :
    ‖mon46 x s‖ = Real.exp (s.re * Real.log x) := by
  simp [mon46,Complex.norm_exp]

theorem monReal46 {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖mon46 x s‖ = x^s.re := by
  rw [monNorm46,Real.rpow_def_of_pos hx,mul_comm]

theorem monCpow46 {x : ℝ} (hx : 0 < x) (s : ℂ) : mon46 x s = (x:ℂ)^s := by
  rw [mon46,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),Complex.ofReal_log hx.le,mul_comm]

theorem monTimes46 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    mon46 (x*y) s = mon46 x s * mon46 y s := by
  simp [mon46,Real.log_mul hx.ne' hy.ne',mul_add,Complex.exp_add]

theorem monPow46 (x : ℝ) (j : ℕ) (s : ℂ) :
    mon46 (x^j) s = mon46 x s ^ j := by
  rw [mon46,mon46,Real.log_pow,← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem monInverse46 (x : ℝ) (s : ℂ) : mon46 x⁻¹ s = mon46 x (-s) := by
  simp [mon46]

theorem monWave46 (x t : ℝ) :
    mon46 x (1+t*Complex.I) = (Real.exp (Real.log x):ℂ)*wave45 x t := by
  rw [mon46,add_mul,one_mul,Complex.exp_add,Complex.ofReal_exp,wave45]
  push_cast
  ring_nf

theorem monDiff46 (x : ℝ) : Differentiable ℂ (mon46 x) := by
  unfold mon46
  fun_prop

def Lterm46 (a : ℕ → ℂ) (χ : Char45 q) (s : ℂ) (b : ℕ) :=
  χ (b:ZMod q) * a b * mon46 b (-s)
def series46 (a : ℕ → ℂ) (χ : Char45 q) (s : ℂ) :=
  ∑' b : ℕ, Lterm46 a χ s b

variable [Fact q.Prime]
theorem LtermBound46 (χ : Char45 q) {s : ℂ} (h : 1 < s.re) (a : ℕ → ℂ) (b : ℕ) :
    ‖Lterm46 a χ s b‖ ≤ ‖a b‖ / (b:ℝ)^s.re := by
  by_cases t : b = 0
  · have z : s.re ≠ 0 := by linarith
    simp [Lterm46,t,MulChar.map_zero,Real.zero_rpow z]
  rw [Lterm46,norm_mul,norm_mul,monReal46 (by positivity),Complex.neg_re,
    Real.rpow_neg (by positivity),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (by positivity)

theorem Labs46 (u : absolute44 a) (χ : Char45 q) {s : ℂ} (h : 1 < s.re) :
    Summable fun b => ‖Lterm46 a χ s b‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (LtermBound46 χ h a) (u _ h)

end Spec
end Estimate
end MX19
