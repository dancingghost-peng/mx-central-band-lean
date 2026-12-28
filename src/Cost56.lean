import Center56
import Near56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real
-- Specialization of Tail54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {q : ℕ} {Q : Finset ℕ}
theorem mix_bound (f : Frame H i d) (a : Room H) (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖mixY (cell H i hw X κ) q y‖ ≤ 3*(H:ℝ)^4 := by
  have h := crude_center (X:=X) (hw:=hw) (κ:=κ) f a hq
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_filter_le ((cell H i hw X κ).image inn)
    (fun t => times t % q = y%q))
  have he : ((hits (cell H i hw X κ) q y).card:ℝ) ≤ (H:ℝ)^2 :=
    hc.trans (pair_crude f a)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (b:=((H:ℝ)^2)^2+2*H^2*((H:ℝ)^2))
  · gcongr
  exact le_of_eq (by ring)

theorem inner_tail (c : Context H i d X) (hw : 0 < W) (κ : Key)
    (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖((Qs d).val q:ℂ)*high X q y (M H i).test * mixY (cell H i hw X κ) q y -
      ∑ h ∈ modes54 H i d, MX54.atom (Qs d) (M H i) (cell H i hw X κ) X h q y‖ ≤
    firstLoss H*(3*(H:ℝ)^4) := by
  obtain ⟨f⟩ := c.geom
  have hq' := digits f hq
  have hp : 0 < q := by omega
  have hu := f.first_info.1
  have he := (first_cut (M H i).test hp X y (by positivity : 0 < (firstCut H i d:ℝ))
    MX52.order _ (freq_out _)).trans (first_fee f c.prep hp hq'.2.2)
  have hsub : partialHigh X q y (M H i).test (frequencies (firstCut H i d)) =
      ∑ h ∈ modes54 H i d, freqTerm (M H i).test q (root X q y) h := by
    have h₀ (S : Finset ℤ) : S.erase 0 = S.filter (fun h => h ≠ 0) := by
      ext; simp [and_comm]
    simp only [partialHigh,modes54,h₀]
    rw [sum_filter]
    apply sum_congr rfl
    intro h _
    by_cases hz : h = 0 <;> simp [hz]
  simp only [MX54.atom,←sum_mul,←mul_sum,←hsub,←sub_mul,←mul_sub,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (shape_le (Qs d) q)).trans he)
    (mix_bound f c.ok hq y) (norm_nonneg _) (by unfold firstLoss;positivity)

theorem tail (c : Context H i d X) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H i hw X κ hq d) (M H i).test X -
      ∑ h ∈ modes54 H i d, single (Qs d) (M H i) (cell H i hw X κ) X h‖ ≤ 1 := by
  obtain ⟨f⟩ := c.geom
  have hc := qcrude f c.ok
  have hx := f.h
  have hp := zero_lt_one.trans hx
  rw [corr_expand (Qs d) _ _ _ (real_block f) rfl]
  unfold single
  rw [sum_comm (s:=modes54 H i d),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have ht : 0 ≤ firstLoss H*(3*(H:ℝ)^4) := by unfold firstLoss;positivity
  apply le_trans (b:=(H:ℝ)^2*(H^2*(firstLoss H*(3*(H:ℝ)^4))))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc.1 (by positivity :
      0 ≤ (H:ℝ)^2*(firstLoss H*(3*(H:ℝ)^4))))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro q hq'
    rw [sum_comm (s:=modes54 H i d),←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc.2 q hq') ht)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun y _ => inner_tail c hw κ hq' y)
  have hh := (high_room c.ok).2.1
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  nlinarith [le_self_pow₀ hx.le (by decide : 32 ≠ 0)]

end

-- Specialization of Cross54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
theorem cross_cost (c : Context H i d X) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, linear (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤ cross H i d := by
  obtain ⟨f⟩ := c.geom
  let C := cell H i hw X κ
  let A := C.image inn
  have hc : (A.card:ℝ) ≤ MX54.mass H i := pair_count f
  have he : 0 ≤ onePair H i d := by unfold onePair T;positivity
  have hp : 0 ≤ MX54.mass H i := by unfold MX54.mass B;positivity
  have hs (q : ℕ) (hq : q ∈ block (Qs d).n) :=
    linear_pair (Qs d) (M H i) C X h (Nat.zero_lt_one.trans (digits f hq).1)
  change ‖∑ q ∈ block (Qs d).n, linear (Qs d) (M H i) C X h q‖ ≤ _
  rw [sum_congr rfl hs,sum_comm]
  apply (norm_sum_le _ _).trans
  unfold cross
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg hp he))
  rw [←nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc he)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun y hy => one_row c hx hy hh

end

-- Specialization of Constant54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
theorem constant_cost (c : Context H i d X) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, square (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤
      billK H i d := by
  obtain ⟨f⟩ := c.geom
  have hx := c.lo
  have hX := c.hi
  have hb := f.big
  have hu : h.natAbs ≤ H := by
    have ht := f.first_info.2.2.2.2
    have hm := (mode54 hh).2
    have hj := Jle f
    omega
  have hz : 0 < (h*X).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos (mode54 hh).1 (by omega)
  have hv : (h*X).natAbs ≤ H^8 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hu hX.le).trans ((show H*(2*H) ≤ H^3 by
      nlinarith [Nat.mul_le_mul_right (H^2) hb]).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq (q : ℕ) (hq : q ∈ block (Qs d).n) : 0 < q ∧ q ≤ 5*(Qs d).n :=
    ⟨Nat.zero_lt_one.trans (digits f hq).1,(digits f hq).2.2⟩
  have he := ram_any _ hq (by decide : 0 < 1) hz
  simp only [mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun q hq => row_cost (X:=X) (hw:=hw) (κ:=κ) f c.ok c.divs hq h)).trans
  rw [←mul_sum,billK]
  have := (Qs d).pos
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (c.divs _ hv)
    (by positivity : 0 ≤ 5*((Qs d).n:ℝ)))) (by positivity)

end

-- Specialization of Exponent54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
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
  unfold billK MX54.mid B T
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
  unfold cross MX54.mass onePair B T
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

end

-- Specialization of Combined54 to the W region.
section
open MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open Real
open MX52 MX52A
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
variable {Q : Finset ℕ}
theorem corr_bound (c : Context H i d X) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H i hw X κ hq d) (M H i).test X‖ ≤ nearCap H i d/2 := by
  obtain ⟨f⟩ := c.geom
  have hv : (H:ℝ) ≤ nearCap H i d := by
    rw [nearCap,le_div_iff₀ (pow_pos c.ok.pos _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ c.ok.oneL
      (by decide : 390 ≤ 400)).trans (c.ok.drift.trans (lower_rate f))) (by positivity)
  let F := single (Qs d) (M H i) (cell H i hw X κ) X
  have he (h : ℤ) (hh : h ∈ modes54 H i d) :
      ‖F h‖ ≤ billK H i d + 2*cross H i d := by
    unfold F
    rw [single_split]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact add_le_add (constant_cost c hh) (mul_le_mul_of_nonneg_left (cross_cost c hh) (by norm_num))
  apply (norm_le_norm_sub_add _ (∑ h ∈ modes54 H i d, F h)).trans
  apply le_trans (add_le_add (tail c hw κ hq) ((norm_sum_le _ _).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,modes54,Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,small_k f,small_cross f,(high_room c.ok).2.1]

theorem pair_bill (ls : LS) (sw : PrimeSW H) (c : Context H i d X)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    bill53 H i hw X κ hq d ≤ nearCap H i d := by
  obtain ⟨f⟩ := c.geom
  unfold bill53
  dsimp only
  exact (add_le_add (zero_bound ls sw c.ok f c.lo c.hi hw κ hq)
    (corr_bound c hw κ hq)).trans (by linarith)

end

-- Specialization of Fiber55 to the W region.
section
open MX55
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}
theorem all_prod (a : Room H) (hi : Good H i) {x : Four} (hx : x ∈ rows55 H i hw) :
    x.prod ≤ H^3 := by
  obtain ⟨y,hy,_,ht,_⟩ := hi
  have hy' : y ∈ tile H (dims H i) := hy
  have hx' : x ∈ tile H (dims H i) := ((lab H i).tag_mem hx).2
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx'
  obtain ⟨⟨u',v'⟩,k',j'⟩ := tile_mem.mp hy'
  have step {l m r : ℕ} (h : m ∈ roughAxis H l (2*l)) (g : r ∈ roughAxis H l (2*l)) :
      m ≤ 2*r :=
    (mem_Ico.mp (mem_filter.mp h).1).2.le.trans (Nat.mul_le_mul_left _ (mem_Ico.mp (mem_filter.mp g).1).1)
  have hH : 10 ≤ H := by exact_mod_cast (high_room a).2.1
  calc
    x.prod ≤ (2*y.k*(2*y.j))*(2*y.u*(2*y.v)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (step k k') (step j j')) (Nat.mul_le_mul (step u u') (step v v'))
    _ = 16*y.prod := by unfold Four.prod; ring
    _ ≤ 16*H := by omega
    _ ≤ H^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)

theorem fiber55 (a : Room H) (hi : Good H i)
    {s : Finset Four} (hs : s ⊆ rows55 H i hw) (hn : n ∈ s.image Four.prod) :
    ((s.filter (fun x => x.prod = n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (hs hx)
  have ht := few (by exact_mod_cast (show 1 < H from a.big)) hp (all_prod a hi (hs hx)) hr
  apply (Nat.cast_le.mpr (fiber_three s hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 3

theorem grid_cap (a : Room H) (hi : Good H i) (X : ℕ) :
    ((((lab H i).grid hw).prune X).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fiber55 a hi (hw:=hw) (filter_subset (eligible X) (rows55 H i hw)) hn)

end

-- Specialization of Prune55 to the W region.
section
open MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}
theorem lost_card (a : Room H) (hd : Divs H) (hi : Good H i)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) :
    ((lost H i hw X t).card:ℝ) ≤ 2*(T H*(H/MX48.cut H))*MX53.B^3 := by
  let S := lost H i hw X t
  have hs : (S.image Four.prod).card ≤ (bad1 H X ∪ bad2 H).card :=
    card_le_card (lost_support hx ht)
  have hb := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hs).trans (exceptional a hd hX)) (by positivity : 0 ≤ MX53.B^3))
  change (S.card:ℝ) ≤ _
  rw [←mul_one (S.card:ℝ),←nsmul_eq_mul,←sum_const,
    ←sum_fiberwise_of_maps_to (g:=Four.prod) (t:=S.image Four.prod)
      (fun x hx => mem_image_of_mem _ hx),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact fiber55 a hi (s:=S) lost_subset hn

theorem pruning (a : Room H) (hd : Divs H) (hi : Good H i)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    boundaryCharge (lost H i hw X t) Q X ≤ 3*MX53.B^3*size H 18 := by
  have hh := a.big
  have hh' : 0 < H := by omega
  have hl := a.pos
  have hb := MX53.bp
  have hc : 0 < MX48.cut H := by unfold MX48.cut;positivity
  have ht' : 1 ≤ T H := tlarge a
  have htau (x : Four) : ((X-x.prod).divisors.card:ℝ) ≤ T H := by
    apply hd
    exact (show X-x.prod ≤ H^2 by nlinarith [Nat.sub_le X x.prod]).trans
      (Nat.pow_le_pow_right hh' (by decide))
  have hs : Grid.mainCost Q ≤ 4*T H :=
    (sum_phi a hq).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL
      (by decide : 2 ≤ 400)).trans a.drift) (by norm_num))
  have hm : (H:ℝ)/MX48.cut H*(T H)^2 ≤ size H 18 := by
    rw [size,div_mul_eq_mul_div,div_le_div_iff₀ hc (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain a) (by positivity)
  unfold boundaryCharge
  apply le_trans (b:=∑ _x ∈ lost H i hw X t, (5/4:ℝ)*T H)
  · apply sum_le_sum
    intro x _
    change 1/4*((↑(X-x.prod).divisors.card:ℝ)+Grid.mainCost Q) ≤ _
    linarith [htau x]
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (lost_card (hw:=hw) a hd hi hx hX ht)
    (by positivity : 0 ≤ (5/4:ℝ)*T H)).trans
  calc
    _ = (5/2:ℝ)*MX53.B^3*(H/MX48.cut H*(T H)^2) := by ring
    _ ≤ _ := by gcongr;norm_num

end

-- Specialization of Outer55 to the W region.
section
open MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}
theorem endpoint (a : Room H) (hi : Good H i) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    (((lab H i).grid hw).prune X).endpoint Q X t ≤ 40*MX53.B^3*size H 18 := by
  let g := ((lab H i).grid hw).prune X
  have hw' : (g.width t:ℝ) ≤ 32*size H (2*18+4) := by
    change (↑(2*(15*t/width H+1)):ℝ) ≤ _
    push_cast
    exact width_le a ht
  have hb := MX53.bp
  unfold Grid.endpoint
  apply (mul_le_mul (div_le_div_of_nonneg_right (grid_cap (hw:=hw) a hi X) (by norm_num : (0:ℝ) ≤ 4))
    (short_bound a hx hX hq hw') (by unfold Grid.mainCost;positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end

end MX56
