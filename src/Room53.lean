import Rough53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

structure Room (H : ℕ) : Prop where
  big : 2 ≤ H
  large : 512 ≤ logScale H
  mul : 5*B^2 ≤ logScale H
  scale : 1+log (25*(H:ℝ)) ≤ (logScale H)^2
  base : 1/log 2+1 ≤ logScale H
  one : 1 ≤ log H
  lo : log H ≤ logScale H
  drift : (logScale H)^400 ≤ T H

theorem room53 : ∀ᶠ H in atTop, Room H := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,h.eventually (eventually_ge_atTop 512),
    h.eventually (eventually_ge_atTop (5*B^2)), h.eventually (eventually_ge_atTop (1/log 2+1)),
    h.eventually (eventually_ge_atTop (1+log 25)),growth 400 (2^400)]
    with H hh he hb hl hf hg
  change 512 ≤ log H at he
  change 5*B^2 ≤ log H at hb
  change 1/log 2+1 ≤ log H at hl
  change 1+log 25 ≤ log H at hf
  have hx : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hp : (0:ℝ) < H := by linarith
  have hs : log H ≤ logScale H := log_le_log hp (by linarith : (H:ℝ) ≤ 2*H)
  have hu : logScale H ≤ 2*log H := by
    rw [logScale,log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]
  refine ⟨hh,he.trans hs,hb.trans hs,?_,hl.trans hs,by linarith,hs,?_⟩
  · rw [log_mul (by norm_num) hp.ne']
    nlinarith
  apply (pow_le_pow_left₀ (by linarith) hu 400).trans
  rw [mul_pow]
  exact hg

variable {H i d : ℕ}
theorem Room.oneL (a : Room H) : 1 ≤ logScale H := by linarith [a.large]
theorem Room.pos (a : Room H) : 0 < logScale H := zero_lt_one.trans_le a.oneL

theorem lower_rate (f : Frame H i d) : T H ≤ MX50.rate H i d := by
  have hk := (K H i).pos
  have hj := f.jp
  have hq := (Qs d).pos
  rw [T, MX50.rate, show (N H i).n = (K H i).n * J H i from rfl,Nat.cast_mul,
    ←le_logb_iff_rpow_le f.h (by positivity), logb_div (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity)]
  obtain ⟨_,hf,_,_,_⟩ := lengths f.box
  have := f.Kl
  have := f.Jl
  have := f.q.2
  unfold ε at *
  linarith

theorem radius_bound (f : Frame H i d) (a : Room H) {D R : ℕ} (hd : 400 ≤ D)
    (hr : R ≤ radius H i d D) :
    (2*(R:ℝ)+1)*(logScale H)^400 ≤ 3*MX50.rate H i d := by
  have hl := a.pos
  have hu : (R:ℝ) ≤ MX50.rate H i d/(logScale H)^D := by
    unfold MX50.rate
    rw [div_div]
    exact (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
  have h₁ := (le_div_iff₀ (pow_pos hl D)).mp hu
  have h₂ := a.drift.trans (lower_rate f)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.oneL hd) (Nat.cast_nonneg (α:=ℝ) R)
  linarith
end MX53
