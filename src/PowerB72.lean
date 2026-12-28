import NearB72
import OffB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX52A MX53
def weightSq (H i d : ℕ) := (400*MX50.rate H i d*(N H i).n*(K H i).n)*(deltaH H)^2
def reserve (H i d : ℕ) := (H:ℝ)*MX50.rate H i d/T H

theorem reserve_le (a : Room H) (i d : ℕ) : reserve H i d ≤ nearCap H i d := by
  unfold reserve nearCap
  have := a.pos
  apply div_le_div_of_nonneg_left (by unfold MX50.rate;positivity) (by positivity)
  exact (pow_le_pow_right₀ a.oneL (by decide : 390 ≤ 400)).trans a.drift

theorem zero_room (f : Frame H i d) :
    weightSq H i d * zBound H i d ≤ (reserve H i d)^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^14) : logb H c ≤ 14*ε := by
    have ha := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at ha
    push_cast at ha
    linarith [f.tiny]
  have c0 := aux 3 (by norm_num) (by norm_num)
  have c1 := aux 16 (by norm_num) (by norm_num)
  have c2 := aux 5000 (by norm_num) (by norm_num)
  have c4 := aux 400 (by norm_num) (by norm_num)
  unfold weightSq reserve zBound MX50.unitCost MX50.factor MX50.rate T deltaH
  rw [hn,←logb_le_logb hh (by positivity) (by positivity)]
  simp (disch := positivity) only [logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨hz,hf,hg,hj',hp'⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.Kl
  have := f.Jl
  have := f.q.1
  have := f.q.2
  have := f.tiny
  have := f.box.total
  have := f.box.loK
  have := f.box.high
  have := f.box.loJ
  have := f.box.jk
  unfold ε at *
  linarith

theorem off_room (f : Frame H i d) :
    weightSq H i d * offBound H i d ≤ (reserve H i d)^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^14) : logb H c ≤ 14*ε := by
    have ha := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at ha
    push_cast at ha
    linarith [f.tiny]
  have c0 := aux 5 (by norm_num) (by norm_num)
  have c1 := aux 8 (by norm_num) (by norm_num)
  have c2 := aux 20 (by norm_num) (by norm_num)
  have c4 := aux 400 (by norm_num) (by norm_num)
  unfold weightSq reserve offBound each per MX51.ceiling MX50.factor MX50.rate T deltaH
  rw [hn,←logb_le_logb hh (by positivity) (by positivity)]
  simp (disch := positivity) only [sqrt_eq_rpow,logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨hz,hf,hg,hj',hp'⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.Kl
  have := f.Jl
  have := f.q.1
  have := f.q.2
  have := f.tiny
  have := f.box.total
  have := f.box.loK
  have := f.box.high
  have := f.box.loJ
  have := f.box.jk
  unfold ε at *
  linarith

theorem tail_room (f : Frame H i d) :
    weightSq H i d * firstCap H i d ≤ (reserve H i d)^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^14) : logb H c ≤ 14*ε := by
    have ha := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at ha
    push_cast at ha
    linarith [f.tiny]
  have c0 := aux 5 (by norm_num) (by norm_num)
  have c4 := aux 400 (by norm_num) (by norm_num)
  unfold weightSq reserve firstCap lineCap firstLoss MX50.rate T deltaH
  rw [hn,←logb_le_logb hh (by positivity) (by positivity)]
  simp (disch := positivity) only [logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨hz,hf,hg,hj',hp'⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.Kl
  have := f.Jl
  have := f.q.1
  have := f.q.2
  have := f.tiny
  have := f.box.total
  have := f.box.loK
  have := f.box.high
  have := f.box.loJ
  have := f.box.jk
  unfold ε at *
  linarith

end MXB72

