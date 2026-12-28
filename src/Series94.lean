import Cusp94
import Sum94
import Circle94
import Mathlib.Analysis.Normed.Group.FunctionSeries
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


def scaled (n : ℕ) (f : ℍ → ℂ) (k : ℤ) (z : ℍ) : ℂ :=
  z.im^2 • term n k (row f z.im) z.re
def major (n : ℕ) (l : ℝ) (f : ℍ → ℂ) (k : ℤ) : ℝ :=
  1/(n:ℝ) * (start n l ^2 * ‖coeff n k (plane40 f) (start n l)‖)

variable (p : 1 ≤ (n:ℝ)) (e : Eigen37 l f)
    (m : IntegrableOn (mass n f) (Ioi 1))
    (period : ∀ y, 0 < y → Function.Periodic (row f y) n)
    (vanish : ∀ y, 0 < y → (∫ x in (0:ℝ)..n, row f y x) = 0)

include p e period vanish
theorem major_sum : Summable (major n l f) := by
  have h := zero_lt_one.trans_le (high_start p l)
  exact ((summable_row e (zero_lt_one.trans_le p) h (period _ h)
    (vanish _ h)).mul_left (start n l^2)).mul_left _

theorem sum_value (z : ℍ) : HasSum (fun k => scaled n f k z) (z.im^2 • f z) := by
  have h := z.im_pos
  have q := zero_lt_one.trans_le p
  have s := series q (period _ h) (atPt40 e.cont40 h)
    (summable_row e q h (period _ h) (vanish _ h)) z.re
  have b : row f z.im z.re = f z := plane_pt f z.re h
  rw [b] at s
  exact s.const_smul (z.im^2)

include m
theorem major_bound (k : ℤ) (z : ℍ) (h : start n l ≤ z.im) :
    ‖scaled n f k z‖ ≤ major n l f k := by
  have i := zero_lt_one.trans_le p
  rw [scaled,norm_smul,Real.norm_of_nonneg (sq_nonneg _),term_norm i,mul_left_comm,major]
  exact mul_le_mul_of_nonneg_left (uniform_mode p e m period vanish k h) (by positivity)

theorem uniform_series :
    TendstoUniformlyOn (fun I : Finset ℤ => fun z => ∑ k ∈ I, scaled n f k z)
      (fun z : ℍ => z.im^2 • f z) atTop {z : ℍ | start n l ≤ z.im} := by
  have s := major_sum p e period vanish
  have b : ∀ k z, z ∈ {z : ℍ | start n l ≤ z.im} →
      ‖scaled n f k z‖ ≤ major n l f k := major_bound p e m period vanish
  apply (tendstoUniformlyOn_tsum s b).congr_right
  intro z _
  exact (sum_value p e period vanish z).tsum_eq

theorem pointwise (z : ℍ) (h : start n l ≤ z.im) :
    ‖f z‖ ≤ (∑' k, major n l f k) / z.im^2 := by
  have b := (sum_value p e period vanish z).norm_le_of_bounded
    (major_sum p e period vanish).hasSum (fun k => major_bound p e m period vanish k z h)
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at b
  exact (le_div_iff₀ (pow_pos z.im_pos 2)).mpr b
end MX94
