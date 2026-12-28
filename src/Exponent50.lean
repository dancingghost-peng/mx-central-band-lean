import Rate50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


theorem outer_le (f : Frame H i d) : outerBound H i d ≤ (H:ℝ)^(997/1000:ℝ) := by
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
  have h₂ := aux 3 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 16 (by norm_num) (by norm_num)
  have h₅ := aux 400 (by norm_num) (by norm_num)
  have h₆ := aux 5000 (by norm_num) (by norm_num)
  unfold outerBound innerBound zBound rate unitCost factor T
  rw [hn,←logb_le_iff_le_rpow hh (by positivity)]
  simp (disch := positivity) only [sqrt_eq_rpow,logb_mul,logb_div,logb_pow,logb_rpow_eq_mul_logb_of_pos,
    logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,hg,_⟩ := lengths f.box
  have := f.Mh
  have := f.Jh
  have := f.Kh
  have := f.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

end MX50
