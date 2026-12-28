import Beta74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V T : ℕ} {P : Finset ℕ}

structure Window (H M N d r : ℕ) : Prop where
  low : (H:ℝ)^(46/100:ℝ) ≤ d
  high : d ≤ H
  m : d ≤ M
  n : d ≤ N
  pos : 0 < r
  top : (r:ℝ) ≤ (H:ℝ)^(19/1000:ℝ)

namespace Window
variable (w : Window H M N d r) (a : MX53.Room H)
include w a
theorem pos_d : 0 < d := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  exact_mod_cast (one_le_rpow hH (by norm_num : (0:ℝ) ≤ 46/100)).trans w.low

theorem cutoff : (↑(2*r):ℝ) ≤ MX48.cut H := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  have hp := zero_lt_one.trans_le hH
  have he : 2 ≤ MX50.T H := (show 2 ≤ logScale H by linarith [a.large]).trans
    ((le_self_pow₀ a.oneL (by decide : (400:ℕ) ≠ 0)).trans a.drift)
  push_cast
  apply (mul_le_mul he w.top (by positivity) (by unfold MX50.T;positivity)).trans
  unfold MX50.T MX48.cut
  rw [←rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hH (by norm_num)

theorem twice_r : 2*r ≤ d := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  exact Nat.cast_le.mp ((w.cutoff a).trans ((rpow_le_rpow_of_exponent_le hH
    (by norm_num : (13:ℝ)/100 ≤ 46/100)).trans w.low))

theorem area : d*(2*r) ≤ M*N := Nat.mul_le_mul w.m ((w.twice_r a).trans w.n)

theorem save (hs : MX50.Divs H) : small d r := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  have hp := zero_lt_one.trans_le hH
  have hd := hs d (w.high.trans (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _))
  apply (mul_le_mul hd (pow_le_pow_left₀ (Nat.cast_nonneg _) w.top 12)
    (by positivity) (by unfold MX50.T;positivity)).trans
  apply le_trans _ (Real.sqrt_le_sqrt w.low)
  unfold MX50.T
  rw [←rpow_mul_natCast hp.le,←rpow_add hp,Real.sqrt_eq_rpow,←rpow_mul hp.le]
  exact rpow_le_rpow_of_exponent_le hH (by norm_num)

theorem log_bound : height d r ≤ 4*logScale H := by
  have hl : 0 < lim r := by have := w.pos;unfold lim;positivity
  have hd := w.pos_d a
  have hc : d * lim r ≤ H^3 := by
    rw [show H^3=H*H^2 by ring]
    exact Nat.mul_le_mul w.high (Nat.pow_le_pow_left ((w.twice_r a).trans w.high) _)
  have he := Real.log_le_log (by positivity : 0 < (d:ℝ)*lim r)
    (show (d:ℝ)*lim r ≤ (H:ℝ)^3 by exact_mod_cast hc)
  rw [Real.log_pow] at he
  push_cast at he
  unfold height;linarith [a.lo,a.oneL]
end Window

end MX74
