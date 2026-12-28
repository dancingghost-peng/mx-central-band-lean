import Strip29
import Weight29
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

theorem tilt_cost {n : ℕ} (hn : n < 15) {d : ℝ} (hd : |d| = 1)
    (t : ℝ) {z : ℂ} (hz : z ∈ tile29 n) :
    d*level29 z.re z.im + (twist29 n d t z).re ≤ 9 := by
  have h : d*(level29 z.re z.im-level29 z.re t) ≤ 17*|z.im-t| := by
    apply (le_abs_self _).trans
    rw [abs_mul,hd,one_mul]
    exact level_diff (tile_sub hn hz) z.im t
  have e : (z.re-(n+1))^2 ≤ ((1:ℝ)/2)^2 := by
    obtain ⟨a,b⟩ := hz
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_le]
    constructor <;> linarith
  have g := sq_nonneg (|z.im-t|-1/2)
  rw [sub_sq,sq_abs] at g
  rw [twist_re]
  linarith

theorem tilt_slow {n : ℕ} (hn : n < 15) {d : ℝ} (hd : |d| = 1)
    (t : ℝ) : Slow Complex.im (tile29 n) (fun z => Complex.exp (twist29 n d t z)) := by
  apply slow_exp (A:=9) (B:=17)
  intro z hz
  have h := level_diff (tile_sub hn hz) z.im 0
  have e : |d*level29 z.re z.im| ≤ 17*|z.im| := by
    rw [abs_mul,hd,one_mul]
    simpa [show level29 z.re 0 = 0 by simp [level29,cap,expo]] using h
  linarith [tilt_cost hn hd t hz,(abs_le.mp e).1]

theorem tilt_eval (n : ℕ) (d : ℝ) (w : ℂ) :
    -(twist29 n d w.im w).re ≤ d*level29 w.re w.im := by
  rw [twist_re,sub_self]
  nlinarith [sq_nonneg (w.re-(n+1))]

end Spec

end Estimate
end MX19
