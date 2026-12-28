import Constant54
import Cross54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

theorem small_k (f : Frame H i d) :
    16*(2*(firstCut H i d:ℝ))*billK H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold billK mid B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

theorem small_cross (f : Frame H i d) :
    16*(2*(firstCut H i d:ℝ))*cross H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold cross mass onePair B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [sqrt_eq_rpow,logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

end MX54
