import Base84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

theorem small_k (f : Geom84 H i d) :
    16*(2*(cutoff84 H i d:ℝ))*billK84 H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((ns i.1 i.2).n:ℝ) = (ks i.1 i.2).n*(MX83.jBase i.1:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold billK84 mid84 B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := MXB72.lengths f.box
  have : logb H (ms i.1).n ≤ f.w := f.data.Mh
  have := f.data.Jh
  have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
  have := f.data.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

theorem small_cross (f : Geom84 H i d) :
    16*(2*(cutoff84 H i d:ℝ))*cross84 H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((ns i.1 i.2).n:ℝ) = (ks i.1 i.2).n*(MX83.jBase i.1:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold cross84 mass84 onePair84 B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [sqrt_eq_rpow,logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := MXB72.lengths f.box
  have : logb H (ms i.1).n ≤ f.w := f.data.Mh
  have := f.data.Jh
  have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
  have := f.data.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

end MX84

