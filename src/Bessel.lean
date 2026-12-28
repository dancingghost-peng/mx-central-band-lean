import MellinData
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000


/-- DLMF 10.2.2, on positive real arguments. -/
def jTerm (ν : ℂ) (x : ℝ) (n : ℕ) :=
  (-((x:ℂ)/2)^2)^n / ((n.factorial:ℂ) * Complex.Gamma ((n:ℂ)+1+ν))

def besselJ (ν : ℂ) (x : ℝ) :=
  ((x:ℂ)/2)^ν * ∑' n : ℕ, jTerm ν x n

theorem j_sum {ν : ℂ} (hv : ν.re = 0) (x : ℝ) : Summable (jTerm ν x) := by
  let z := -((x:ℂ)/2)^2
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*‖z‖))] with n hn
  let a := (n:ℂ)+1+ν
  have ha : a.re = (n:ℝ)+1 := by simp [a,hv]
  have hu : 1 ≤ ‖a‖ := (show (1:ℝ) ≤ a.re by rw [ha]; simp).trans (Complex.re_le_norm _)
  have hnz : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hu)
  have hr : jTerm ν x (n+1) = (z / (((n:ℂ)+1)*a)) * jTerm ν x n := by
    unfold jTerm
    rw [pow_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show (n:ℂ)+1+1+ν = a+1 by unfold a; ring,Complex.Gamma_add_one a hnz]
    unfold a z
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [hr,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_div,norm_mul,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
    rw [← Nat.cast_one (R:=ℂ),← Nat.cast_add,Complex.norm_natCast]; simp]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 1/2*((n:ℝ)+1) := by linarith
    _ ≤ _ := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hu

def testT (T t : ℝ) :=
  Real.exp (-(t/T)^2) * ∏ j ∈ Finset.range 41, (t^2 + ((j:ℝ)+1/2)^2)

def density (T t : ℝ) := testT T t * t * Real.tanh (π*t) / (2*π^2)

def diagonalT (T : ℝ) := ∫ t, density T t

/-- BK (3.15). At t = 0 the choice of representative has no effect. -/
def jPlus (y t : ℝ) :=
  (π:ℂ)*Complex.I / (Real.sinh (π*t):ℂ) *
    (besselJ (2*Complex.I*t) (4*π*y) - besselJ (-2*Complex.I*t) (4*π*y))

def kernelT (T y : ℝ) : ℂ := ∫ t, jPlus y t * (density T t:ℂ)

def logKernel (T x : ℝ) := kernelT T (Real.exp (x/2))

theorem j_orders (t x : ℝ) :
    Summable (jTerm (2*Complex.I*t) x) ∧ Summable (jTerm (-2*Complex.I*t) x) := by
  constructor <;> apply j_sum <;> simp [Complex.mul_re,Complex.mul_im]
end MX18
