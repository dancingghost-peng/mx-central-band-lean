import Piece24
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

def freq (w : Plane) (t : ℝ) := 1+|t|+|2*w 1+t|
theorem freq_ge (w : Plane) (t : ℝ) : 1 ≤ freq w t := by
  unfold freq; linarith [abs_nonneg t,abs_nonneg (2*w 1+t)]

/-- Transform of a single spectral component after j applications
of the Bessel differential operator. For shell 0 one may use the
constant sequence. The last line only needs the local transform test. -/
structure Steps (i n : ℕ) (top : ℝ) (h : ℂ) where
  val : ℕ → ℂ
  start : val 0 = h
  step : ∀ j < n, ((2:ℝ)^i)^2 * ‖val j‖ ≤ ‖val (j+1)‖
  finish : ‖val n‖ ≤ top

theorem Steps.decay {h : ℂ} {i n : ℕ} {top : ℝ} (u : Steps i n top h) :
    ‖h‖ ≤ top / ((2:ℝ)^i)^(2*n) := by
  have ht (m : ℕ) (hm : m ≤ n) : ((2:ℝ)^i)^(2*m) * ‖h‖ ≤ ‖u.val m‖ := by
    induction m with
    | zero => simp [u.start]
    | succ m ih =>
      rw [Nat.mul_succ,pow_add,mul_comm (_ ^ (2*m)),mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
        (u.step m hm)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (ht n le_rfl).trans u.finish

structure Schedule (m : ℕ) where
  H : ℝ
  B : ℝ
  a : ℕ
  b : ℕ
  n : ℕ
  hh : 0 ≤ H
  hb : 0 ≤ B
  order : a+2 ≤ 2*n
  degree : b+(2*n+4) ≤ m

namespace Schedule
variable {m : ℕ} (e : Schedule m)
def raw (w : Plane) (t : ℝ) (i : ℕ) :=
  e.H*((2:ℝ)^i)^e.a*(freq w t)^e.b
def top (t : ℝ) := e.B*(1+|t|)^(2*e.n+4)
def decay (t : ℝ) (i : ℕ) := e.top t / ((2:ℝ)^i)^(2*e.n)
theorem nn (t : ℝ) (i : ℕ) : 0 ≤ e.decay t i := by
  have := e.hb; unfold decay top; positivity
theorem cost (w : Plane) (t : ℝ) (i : ℕ) :
    e.decay t i * e.raw w t i ≤ e.B*e.H*(freq w t)^m*(1/4:ℝ)^i := by
  have h := e.hh
  have h' := e.hb
  have hv : 0 ≤ freq w t := zero_le_one.trans (freq_ge w t)
  have he : ((2:ℝ)^i)^e.a / (2^i:ℝ)^(2*e.n) ≤ (1/4:ℝ)^i := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (4:ℝ)^i = (2^i:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,← pow_add]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) e.order
  have ht : freq w t ^ e.b * (1+|t|)^(2*e.n+4) ≤ freq w t ^ m := by
    apply le_trans _ (pow_le_pow_right₀ (freq_ge w t) e.degree)
    rw [pow_add (freq w t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+|t|)
      (show 1+|t| ≤ freq w t from le_add_of_nonneg_right (abs_nonneg _)) (2*e.n+4)) (by positivity)
  unfold decay top raw
  exact (le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ e.B*e.H by positivity)) he (by positivity) (by positivity))
end Schedule

end Estimate
end MX19
