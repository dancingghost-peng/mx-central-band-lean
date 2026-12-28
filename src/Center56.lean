import Range56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real
-- Specialization of Parameters54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {n q : ℕ} {x : Two} {h : ℤ}
theorem actual_test (f : Frame H i d) (hi : Good H i) (htight : Tight H) (a : Regular H)
    (hX : X < 2*H) (hx : x ∈ (cell H i hw X κ).image inn)
    (hl : h.natAbs ≤ firstCut H i d) :
    SmoothOne (test1 (Qs d) (M H i) (times x) X h) (T H) := by
  apply a
  all_goals
    let q := ((Qs d).n:ℝ)
    let b := (times x:ℝ)
    have ht := one_osc f
    have hp : 0 < MX52.osc H := by linarith
    have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
    have hl' : |(h:ℝ)| ≤ firstCut H i d := by exact_mod_cast (show |h| ≤ (firstCut H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
    have hb : 0 < b := by unfold b;exact_mod_cast (Nat.zero_lt_one.trans (live hx).1)
    have hv : ((N H i).n:ℝ) ≤ 2*b := by
      have he := (mem_Icc.mp (live hx).2.2.2).1
      unfold b;exact_mod_cast (show (N H i).n ≤ 2*times x by omega)
  · change |((M H i).n*h/q)/MX52.osc H| ≤ 16
    have hα : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · change |(h*X/q/b)/MX52.osc H| ≤ 16
    have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f hi htight
    change _ ≤ MX52.osc H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ MX52.osc H*q),
      show 0 ≤ MX52.osc H*q*b by positivity]

end

-- Specialization of Size54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {x : Two} {q : ℕ}
theorem all_scales (f : Frame H i d) (a : Room H) :
    (Qs d).n ≤ (N H i).n ∧ (N H i).n ≤ H ∧ 10*(Qs d).n < (N H i).n := by
  have h : (10:ℝ) < ((N H i).n:ℝ)/(Qs d).n := by
    apply lt_of_lt_of_le _ (a.drift.trans (lower_rate f))
    exact lt_of_lt_of_le (by linarith [a.large]) (le_self_pow₀ a.oneL (by decide))
  have hh : 10*(Qs d).n < (N H i).n := by
    exact_mod_cast (lt_div_iff₀ (by exact_mod_cast (Qs d).pos : 0 < ((Qs d).n:ℝ))).mp h
  exact ⟨by omega,(Nat.le_mul_of_pos_left _ (M H i).pos).trans (MX56.volume f),hh⟩

theorem digits (f : Frame H i d) (h : q ∈ block (Qs d).n) :
    1 < q ∧ (Qs d).n ≤ 2*q ∧ q ≤ 5*(Qs d).n := by
  have ha := f.location.1
  have he := mem_Icc.mp h
  omega

theorem real_block (f : Frame H i d) :
    (Qs d).span.erase 1 = block (Qs d).n := by
  have hh : 1 ∉ block (Qs d).n := fun h => (lt_irrefl 1) (digits f h).1
  exact erase_eq_of_notMem hh

theorem pair_count (f : Frame H i d) :
    (((cell H i hw X κ).image inn).card:ℝ) ≤ 5*(N H i).n * B := by
  let S := (cell H i hw X κ).image inn
  have he : S.image times ⊆ (N H i).span := by
    intro n h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (live hx).2.2.2
  have hb : ((S.image times).card:ℝ) ≤ 5*(N H i).n :=
    by exact_mod_cast (card_le_card he).trans (span_card _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans MX53.bp))
  rw [←nsmul_eq_mul,←sum_const]
  have h : (S.card:ℝ) = ∑ _x ∈ S, (1:ℝ) := by simp
  rw [h,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image times) (g:=times)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (MX53.fiber S n hn (fun x hx => Nat.zero_lt_one.trans (live hx).1)).trans
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact inn_tau f hx

theorem in_size (f : Frame H i d) (a : Room H) (h : x ∈ (cell H i hw X κ).image inn) :
    5*(Qs d).n < times x ∧ times x ≤ 5*(N H i).n ∧ times x ≤ 25*H := by
  have ht := mem_Icc.mp (live h).2.2.2
  have := all_scales f a
  omega

theorem phi_le (f : Frame H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
    1/(q.totient:ℝ) ≤ 2*T H/(Qs d).n := by
  have hh := digits f h
  have hp : 0 < q := by omega
  have hf := Nat.totient_pos.mpr hp
  have he : q ≤ q.divisors.card*q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ht : q ≤ H^8 := by
    have := all_scales f a
    have hb := f.big
    have h₁ : 5*H ≤ H^3 := by nlinarith [Nat.mul_le_mul_right H (show 5 ≤ H^2 by nlinarith)]
    exact (show q ≤ H^3 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hq := (Qs d).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul, mul_assoc]
  exact le_trans (by exact_mod_cast (hh.2.1.trans (Nat.mul_le_mul_left 2 he)) :
    ((Qs d).n:ℝ) ≤ 2*(q.divisors.card*(q.totient:ℝ))) (by gcongr; exact hs _ ht)

theorem center_le (f : Frame H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H i hw X κ) q:ℂ)‖ ≤ MX54.mid H i d := by
  have hp : 0 ≤ T H := zero_le_one.trans (tlarge a)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_count (hw:=hw) (X:=X) (κ:=κ) f) (by positivity :
    0 ≤ 2*T H/(Qs d).n))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  split
  · exact phi_le f a hs h
  positivity

end

-- Specialization of Row54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
structure Context (H i d X : ℕ) : Prop where
  ok : Room H
  geom : Nonempty (Frame H i d)
  idx : Good H i
  lo : H ≤ X
  hi : X < 2*H
  divs : Divs H
  reg : Regular H
  fine : Tight H
  ready : Can H
  weil : Spec.Weil42
  prep : Prep H MX52.order

theorem one_row (c : Context H i d X) {x y : Two} (hx : x ∈ (cell H i hw X κ).image inn)
    (hy : y ∈ (cell H i hw X κ).image inn) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, row (Qs d) (M H i) (times y) (times x) X h q‖ ≤ onePair H i d := by
  obtain ⟨f⟩ := c.geom
  have hn := in_size f c.ok hx
  have hm := in_size f c.ok hy
  have hc := (live hx).2
  have z : (times x).Coprime (-h*(X:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨short_cp (live hx).1 hc.2.1 (mode54 hh).1
      ((mode54 hh).2.trans f.first_info.2.2.2.1),hc.1⟩
  have ht : B ≤ T H := by
    have hL := c.ok.mul
    apply le_trans _ c.ok.drift
    have hb := MX53.bp
    exact le_trans (by nlinarith : B ≤ logScale H) (le_self_pow₀ c.ok.oneL (by decide))
  have hs := all_scales f c.ok
  have hu : (1+log ↑(5*(Qs d).n))^2 ≤ T H :=
    (log_room c.ok (show 5*(Qs d).n ≤ 25*H by omega)).trans
      ((pow_le_pow_right₀ c.ok.oneL (by decide : 4 ≤ 400)).trans c.ok.drift)
  have he := weighted c.weil (c.ready _ _ (Qs d).pos hn.1 hn.2.2) hn.1 (Qs d).pos z
    ((inn_tau f hx).trans ht) (Nat.zero_lt_one.trans (live hy).1) ((inn_tau f hy).trans ht)
    hu (actual_test f c.idx c.fine c.reg c.hi hx (mode54 hh).2)
  have hr (q : ℕ) (h₁ : q ∈ block (Qs d).n) :=
    row_identity (Qs d) (M H i) f.location.1 (digits f h₁).1
      ((digits f h₁).2.2.trans_lt hn.1) (times y) X h
  rw [sum_congr rfl hr,←mul_sum,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  unfold onePair
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  have hT := tlarge c.ok
  gcongr
  exact_mod_cast hn.2.1

end

-- Specialization of Ram54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {q y : ℕ}
theorem row_cost (f : Frame H i d) (a : Room H) (hs : Divs H) (hq : q ∈ block (Qs d).n)
    (h : ℤ) :
    ‖square (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤
    MX54.mid H i d^2*(10*(M H i).n/(Qs d).n)*‖signedKl (h*X) 0 q‖ := by
  have hu := digits f hq
  have hp : 0 < q := by omega
  have ht := (Qs d).pos
  rw [square,const_sum hu.1,norm_mul,norm_mul,norm_pow,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul _ _ (norm_nonneg _) (sq_nonneg _)
  · apply (mul_le_of_le_one_left (by positivity) (shape_le (Qs d) q)).trans
    exact pow_le_pow_left₀ (norm_nonneg _) (center_le f a hs hq) _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    MX49.scaling,norm_mul,Complex.norm_natCast,←div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g_le _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg q)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast hu.2.1
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (M H i).n)]

end

-- Specialization of Toll54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
theorem pair_crude (f : Frame H i d) (a : Room H) :
    (((cell H i hw X κ).image inn).card:ℝ) ≤ (H:ℝ)^2 := by
  apply (pair_count f).trans
  rw [mul_comm 5,mul_assoc,sq]
  exact mul_le_mul (by exact_mod_cast (all_scales f a).2.1) (high_room a).1
    (by unfold B;positivity) (by positivity)

theorem qcrude (f : Frame H i d) (a : Room H) :
    ((block (Qs d).n).card:ℝ) ≤ (H:ℝ)^2 ∧
    ∀ q ∈ block (Qs d).n, ((units q).card:ℝ) ≤ (H:ℝ)^2 := by
  have ht : 5*((Qs d).n:ℝ) ≤ (H:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [(high_room a).2.1]) (by exact_mod_cast
      ((all_scales f a).1.trans (all_scales f a).2.1)) (by positivity) (by positivity)
  exact ⟨le_trans (by exact_mod_cast span_card (Qs d) :
    ((block (Qs d).n).card:ℝ) ≤ 5*(Qs d).n) ht,fun q h => le_trans (by
      rw [unit_card];exact_mod_cast ((Nat.totient_le q).trans (digits f h).2.2) :
      ((units q).card:ℝ) ≤ 5*(Qs d).n) ht⟩

theorem crude_center (f : Frame H i d) (a : Room H) {q : ℕ} (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H i hw X κ) q:ℂ)‖ ≤ (H:ℝ)^2 := by
  have hv := digits f h
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (pair_crude (hw:=hw) (X:=X) (κ:=κ) f a)
  apply le_trans (b:= ∑ _x ∈ (cell H i hw X κ).image inn, (1:ℝ))
  · apply sum_le_sum
    intro x _
    split
    · exact one_div_le_one_div_of_le (by norm_num) hp |>.trans (by norm_num)
    norm_num
  simp

end

-- Specialization of Zero54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
theorem zero_bound (ls : LS) (sw : PrimeSW H) (a : Room H) (f : Frame H i d)
    (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖zeroMode (cover H i hw X κ hq d) (M H i).test‖ ≤ nearCap H i d/2 := by
  let C := cell H i hw X κ
  let s := cover H i hw X κ hq d
  let m := (M H i).n
  let n := (N H i).n
  let q := (Qs d).n
  have hm : 0 < m := (M H i).pos
  have hn : 0 < n := (N H i).pos
  have hp : 0 < q := (Qs d).pos
  have hmn : m*n ≤ H := volume f
  have hu : n ≤ H := (Nat.le_mul_of_pos_left _ hm).trans hmn
  have hρ : (logScale H)^400 ≤ (n:ℝ)/q := a.drift.trans (lower_rate f)
  have hq' : q ≤ n := by
    exact_mod_cast (one_le_div (by positivity : 0 < (q:ℝ))).mp ((one_le_pow₀ a.oneL).trans hρ)
  have hL := a.pos
  have ht : Light C (5*n) := fun t h =>
    ⟨mem_Icc.mpr ⟨(live h).1.le.trans' (by decide : 1 ≤ 1),
      (inn_info h).2.2.2.trans (by change 4*n ≤ 5*n;omega)⟩,inn_tau f h⟩
  have hd (v : ℕ) (hv : v ∈ Icc 1 (5*q)) : Local C v (5*n) ((logScale H)^400) := by
    have hv' := mem_Icc.mp hv
    have hh := a.big
    apply local_sums sw a (Nat.mul_pos (by omega : 0 < X) hv'.1) _ (by
      change 5*n ≤ 25*H;omega)
    exact (Nat.mul_le_mul hX.le (show v ≤ 5*H by omega)).trans (by nlinarith)
  have hr (u : ℕ) (h : u ∈ s.qs) : 0 < u ∧ 5*q ≤ 10*u ∧ u ≤ 5*q := by
    have hh : u ∈ Icc ((q+1)/2) (5*q) := (mem_erase.mp h).2
    have := mem_Icc.mp hh
    omega
  apply le_trans (b:=10*(m:ℝ)/q * ∑ u ∈ s.qs, ∑ y ∈ units u, (err C u y)^2)
  · rw [zeroMode,mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u h
    rw [norm_mul,norm_mul,Complex.norm_real]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · apply (mul_le_of_le_one_left (norm_nonneg _) (show |s.ψ₀ u| ≤ 1 from
        (Real.norm_eq_abs _).symm.le.trans (by exact_mod_cast shape_le (Qs d) u))).trans
      apply (freq_bound (M H i) u).trans
      have hv := (hr u h).1
      have h₁ : (q:ℝ) ≤ 2*u := by exact_mod_cast (show q ≤ 2*u by have := hr u h;omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      change 5*(m:ℝ)*q ≤ _
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro y _
    simp [norm_pow,Complex.norm_real,C]
  apply le_trans _ (pay_zero a (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hmn : (m:ℝ)*n ≤ H) hρ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (average ls ht (by positivity) hd hr).trans
  push_cast
  exact mul_le_mul_of_nonneg_right (by simpa using log_room a (show 5*q ≤ 25*H by omega))
    (by positivity)

end

end MX56
