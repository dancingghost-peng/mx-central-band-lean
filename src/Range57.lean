import Frame57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real
-- Specialization of Det50 to the direct T region.
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem discriminant (f : Frame H i d) (h : j ≠ v) (a : Axes H i X j) (b : Axes H i X v)
    {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) : 0 < (Δ j v x).natAbs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_plane hx
  have hl := f.first_info.2.2.2.1
  have ha := short_cp a.big a.rough h₁ (h₂.trans hl)
  have hb := short_cp b.big b.rough h₃ (h₄.trans hl)
  by_contra! ht
  have hz : x.1*v = x.2*j := sub_eq_zero.mp (show Δ j v x = 0 by omega)
  have he := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  apply h
  exact Nat.dvd_antisymm (ha.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left j x.2.natAbs))
    (hb.dvd_of_dvd_mul_left (he ▸ dvd_mul_left v x.1.natAbs))
theorem Jle (f : Frame H i d) : J H i ≤ H := by
  have := f.jp
  have hh := f.h
  have hp := zero_lt_one.trans hh
  exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<J H i) hp).mp
    (by rw [logb_self_eq_one hh]; linarith [f.Jh,(lengths f.box).1])
theorem sign_card (f : Frame H i d) (hs : Divs H) (hX : X < 2*H)
    (a : Axes H i X j) (b : Axes H i X v) {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    ((sign X j v x).natAbs.divisors.card:ℝ) ≤ T H := by
  have hu : firstCut H i d ≤ H := by have := f.first_info.2.2.2.2; have := Jle f; omega
  have hj : j ≤ 2*H := a.span.2.2.le.trans (Nat.mul_le_mul_left _ (Jle f))
  have hv : v ≤ 2*H := b.span.2.2.le.trans (Nat.mul_le_mul_left _ (Jle f))
  obtain ⟨_,hl,_,hl'⟩ := in_plane hx
  apply hs
  simp only [sign,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  have h := Int.natAbs_sub_le (x.1*v) (x.2*j)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact (Nat.mul_le_mul hX.le (h.trans (Nat.add_le_add (Nat.mul_le_mul (hl.trans hu) hv)
    (Nat.mul_le_mul (hl'.trans hu) hj)))).trans (calc
      _ = 8*H^3 := by ring
      _ ≤ H^5*H^3 := by gcongr; exact (show 8 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left f.big _)
      _ = _ := by ring)

end

-- Specialization of Multi50 to the direct T region.
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
theorem span_tau (f : Frame H i d) (hs : Divs H) {s : MX48.Scale}
    (h : s.n ≤ H^2) {n : ℕ} (hn : n ∈ s.span) (A : Finset Two) :
    ((A.filter (fun x => times x = n)).card:ℝ) ≤ T H := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have := s.pos
  apply (Nat.cast_le.mpr ((pairs A n).resolve_right (by omega))).trans
  exact hs n (hr.trans ((Nat.mul_le_mul (show 5 ≤ H^6 from
    (show 5 ≤ 4^6 by decide).trans (Nat.pow_le_pow_left f.big _)) h).trans (by ring_nf; exact le_rfl)))
theorem scales (f : Frame H i d) : (M H i).n ≤ H^2 ∧ (N H i).n ≤ H^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hk := (K H i).pos
  have h₁ : (M H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(M H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; linarith [f.Mh,f.box.total,f.box.loJ,f.box.loK])
  have h₂ : (K H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(K H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; linarith [f.Kh,f.box.hiK])
  rw [sq]
  exact ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by have := f.big;omega)), Nat.mul_le_mul h₂ (Jle f)⟩

theorem mult_le (f : Frame H i d) (hs : Divs H) (hw : 0 < W) (X : ℕ) (κ : Key) :
    (mult (cell H i hw X κ):ℝ) ≤ T H := by
  apply Nat.le_floor_iff (by unfold T; positivity) |>.mp
  apply Finset.sup_le
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact Nat.le_floor (span_tau f hs (scales f).2 (inner_span hx).1.1 _)

theorem beta_le (f : Frame H i d) (hs : Divs H) (hw : 0 < W) (X : ℕ) (κ : Key) :
    beta2 (cell H i hw X κ) ≤ 5*(M H i).n*(T H)^2 := by
  let C := cell H i hw X κ
  have hc : (Mset C).card ≤ 5*(M H i).n :=
    (card_le_card (show Mset C ⊆ (M H i).span from fun _ h => (mspan h).1)).trans (span_card _)
  apply le_trans (b:=∑ _m ∈ Mset C, (T H)^2)
  · exact sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (span_tau f hs (scales f).1 (mspan hm).1 (C.image out)) 2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

end

-- Specialization of Room53 to the direct T region.
section
open MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX50 MX52A
variable {H i d : ℕ}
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

end

-- Specialization of Axes53 to the direct T region.
section
open MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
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

end

-- Specialization of Scale52 to the direct T region.
section
open MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem one_osc (f : Frame H i d) : 1 ≤ MX52.osc H :=
  Real.one_le_rpow f.h.le (by unfold θ β;norm_num)

theorem tight_room (f : Frame H i d) (hi : Good H i) (htight : Tight H) :
    (firstCut H i d:ℝ) * H ≤ MX52.osc H*(Qs d).n*(N H i).n := by
  have hp := zero_lt_one.trans f.h
  have hx : 0 < logScale H := log_pos (by linarith [f.h] : (1:ℝ) < 2*H)
  have hs := (div_le_iff₀ (pow_pos hx 20)).mp (scale_table hi)
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  rw [← hn] at hs
  calc
    _ ≤ (firstCut H i d:ℝ) * (16*((M H i).n*((N H i).n:ℝ))*(logScale H)^20) := by gcongr
    _ = ((firstCut H i d:ℝ)*(M H i).n)*(16*(logScale H)^20)*(N H i).n := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^α)*(16*(logScale H)^20)*(N H i).n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.first_info.2.1 (by positivity)) (by positivity)
    _ = (16*(logScale H)^20*(H:ℝ)^α)*(Qs d).n*(N H i).n := by ring
    _ ≤ _ := by gcongr; exact htight

end


end MX57
