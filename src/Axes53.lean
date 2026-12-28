import Rough53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

theorem volume (f : Frame H i d) : (M H i).n * (N H i).n ≤ H := by
  have hm := (M H i).pos
  have hk := (K H i).pos
  have hj := f.jp
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have he : ((M H i).n:ℝ) * ((K H i).n*(J H i:ℝ)) ≤ H := by
    rw [←logb_le_logb hh (by positivity) hp,logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_self_eq_one hh]
    linarith [f.Mh,f.Jh,f.Kh,f.box.total]
  change (M H i).n * ((K H i).n*J H i) ≤ H
  exact_mod_cast he

theorem small_axis (f : Frame H i d) {s : MX48.Scale} (hs : s.n ≤ H^2)
    {n : ℕ} (hn : n ∈ s.span) : n ≤ H^3 := by
  have hl : 5 ≤ H := by
    have hx : (5:ℝ) ≤ H := by
      have h := (logb_le_iff_le_rpow f.h (by norm_num : (0:ℝ)<2)).mp f.tiny
      by_contra! hh
      have hu := rpow_le_rpow_of_exponent_le f.h.le (by unfold ε;norm_num : ε ≤ (1:ℝ)/3)
      have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (h.trans hu) 3
      rw [← rpow_mul_natCast (by positivity),show 1/3*((3:ℕ):ℝ) = 1 by norm_num,rpow_one] at h₁
      linarith
    exact_mod_cast hx
  exact (mem_Icc.mp hn).2.trans ((Nat.mul_le_mul hl hs).trans (by ring_nf;exact le_rfl))

theorem inn_tau (f : Frame H i d) {a : Two} (h : a ∈ (cell H i hw X κ).image inn) :
    tau (times a) ≤ B := by
  obtain ⟨hp,_,hr,hn⟩ := live h
  exact few f.h (Nat.zero_lt_one.trans hp) (small_axis f (scales f).2 hn) hr

theorem out_tau (f : Frame H i d) {a : Two} (h : a ∈ (cell H i hw X κ).image out) :
    0 < times a ∧ tau (times a) ≤ B := by
  have hu := (mspan (show times a ∈ Mset (cell H i hw X κ) from mem_image_of_mem times h)).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have ht := tile_mem.mp ((lab H i).tag_mem (mem_filter.mp (mem_filter.mp hx).1).1).2
  obtain ⟨⟨hu',hv⟩,_,_⟩ := ht
  have ha := (mem_filter.mp hu').2
  have hb := (mem_filter.mp hv).2
  have hp : 0 < times (out x) := Nat.mul_pos (Nat.zero_lt_one.trans ha.1) (Nat.zero_lt_one.trans hb.1)
  exact ⟨hp, few f.h hp (small_axis f (scales f).1 hu) (rough_prod ha.2 hb.2)⟩

theorem beta (f : Frame H i d) (hw : 0 < W) (X : ℕ) (κ : Key) :
    beta2 (cell H i hw X κ) ≤ 5*(M H i).n*B^2 := by
  let C := cell H i hw X κ
  have hc : (Mset C).card ≤ 5*(M H i).n :=
    (card_le_card (show Mset C ⊆ (M H i).span from fun _ h => (mspan h).1)).trans (span_card _)
  apply le_trans (b:=∑ _m ∈ Mset C, B^2)
  · apply sum_le_sum
    intro m hm
    unfold MX19.beta
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    apply (fiber (C.image out) m hm (fun x hx => (out_tau f hx).1)).trans
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (out_tau f hx).2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
end MX53
