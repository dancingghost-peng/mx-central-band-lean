import Frame85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real
open MXB72 (lengths deltaH TinyDiv Uniform each nonneg per per_pos extra offBound weightSq reserve reserve_le major major_pos)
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
theorem scales {H i d : ℕ} (f : Frame H i d) : (M H i).n ≤ H^2 ∧ (N H i).n ≤ H^2 := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hk := (K H i).pos
  have h₁ : (M H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(M H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; linarith [f.Mh,f.box.total,f.box.loJ,f.box.loK])
  have h₂ : (K H i).n ≤ H := by
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(K H i).n) hp).mp
      (by rw [logb_self_eq_one hh]; have := f.Kh; unfold ε at this; linarith [f.box.hiK])
  rw [sq]
  exact ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by have := f.big;omega)), Nat.mul_le_mul h₂ (Jle f)⟩

section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
theorem span_tauw (f : Frame H i d) (hs : TinyDiv H) {s : MX48.Scale}
    (h : s.n ≤ H^2) {n : ℕ} (hn : n ∈ s.span) (A : Finset Two) :
    ((A.filter (fun x => times x = n)).card:ℝ) ≤ deltaH H := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have := s.pos
  apply (Nat.cast_le.mpr ((pairs A n).resolve_right (by omega))).trans
  exact hs n (hr.trans ((Nat.mul_le_mul (show 5 ≤ H^6 from
    (show 5 ≤ 4^6 by decide).trans (Nat.pow_le_pow_left f.big _)) h).trans (by ring_nf; exact le_rfl)))

end
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem t_onew (f : Frame H i d) : 1 ≤ deltaH H := one_le_rpow f.h.le (by norm_num)

end

-- Specialization of Shared51 to the merged-axis region.
section
open MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem twoH (f : Frame H i d) : 2*H ≤ H^8 := by
  have hb := f.big
  have h : 2 ≤ H^7 := (show 2 ≤ 4^7 by decide).trans (Nat.pow_le_pow_left hb _)
  exact (Nat.mul_le_mul_right _ h).trans (by ring_nf;exact le_rfl)

theorem r_shared (f : Frame H i d) (hs : TinyDiv H) (hj : Axes H i X j)
    (hv : Axes H i X v) (he : j ≠ v) (S : Finset ℤ) :
    ((S.filter (fun r => r ∣ (j:ℤ)-v)).card:ℝ) ≤ 2*deltaH H := by
  let n := ((j:ℤ)-v).natAbs
  have hn : n ≠ 0 := by unfold n; omega
  have hh := (Nat.mul_le_mul_left 2 (Jle f)).trans (twoH f)
  have hu : n ≤ H^8 := by
    have := hj.span.2.2.le.trans hh
    have := hv.span.2.2.le.trans hh
    unfold n
    omega
  let A := n.divisors.image (fun m : ℕ => (m:ℤ))
  have hb : S.filter (fun r => r ∣ (j:ℤ)-v) ⊆ A ∪ A.image Neg.neg := by
    intro r hr
    have hd := (mem_filter.mp hr).2
    have hh : r.natAbs ∈ n.divisors := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,hn⟩
    have hm : (r.natAbs:ℤ) ∈ A := mem_image_of_mem (fun m : ℕ => (m:ℤ)) hh
    apply mem_union.mpr
    rcases le_total 0 r with h|h
    · exact Or.inl (by simpa [Int.natCast_natAbs,abs_of_nonneg h] using hm)
    · exact Or.inr (mem_image.mpr ⟨_,hm,by omega⟩)
  have hc : A.card ≤ n.divisors.card := card_image_le
  have ht := (card_le_card hb).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (card_image_le.trans hc)))
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add (hs n hu) (hs n hu)

end

-- Specialization of Scale51 to the merged-axis region.
section
open MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem room (f : Frame H i d) :
    (firstCut H i d:ℝ) * H ≤ deltaH H*(Qs d).n*(N H i).n := by
  have hh := f.h
  have h := zero_lt_one.trans hh
  have hq := (Qs d).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hu := f.first_info.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  rw [hn,deltaH,←logb_le_logb hh (by positivity) (by positivity)]
  simp (disch := positivity) only [logb_mul,logb_rpow h hh.ne',logb_self_eq_one hh]
  have := f.first_info.2.2.1
  have := f.Kl
  have := f.Jl
  have := f.q.1
  unfold ε at *
  linarith

theorem params (f : Frame H i d) (a : Axes H i X j) (hX : X < 2*H)
    {k : ℕ} (hk : k ∈ ks H i r) {l : ℤ} (hl : l.natAbs ≤ firstCut H i d) :
    let q := ((Qs d).n:ℝ)
    let b := (k:ℝ)*j
    |b/(N H i).n| ≤ 16 ∧
    |((M H i).n*l/q)/deltaH H| ≤ 16 ∧ |(l*X/q/b)/deltaH H| ≤ 16 := by
  intro q b
  have ht := t_onew f
  have hp : 0 < deltaH H := by linarith
  have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
  have hn : 0 < ((N H i).n:ℝ) := by exact_mod_cast (N H i).pos
  have hl' : |(l:ℝ)| ≤ firstCut H i d := by exact_mod_cast (show |l| ≤ (firstCut H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
  have hs := MX50.span hk
  have hb : 0 < b := by have := a.big;have := hs.1.1; unfold b; positivity
  have hv : ((N H i).n:ℝ) ≤ 2*b := by
    have he : (N H i).n ≤ 2*k*j := Nat.mul_le_mul hs.2 a.span.2.1
    unfold b; rw [←mul_assoc]; exact_mod_cast he
  have hw : b ≤ 10*(N H i).n := by
    have he : k*j ≤ 10*(N H i).n := (Nat.mul_le_mul hs.1.2 a.span.2.2.le).trans
      (by change _ ≤ 10*((K H i).n*J H i); unfold J;apply le_of_eq;ring)
    unfold b; exact_mod_cast he
  refine ⟨by rw [abs_of_pos (by positivity : 0 < b/(N H i).n),div_le_iff₀ hn];linarith,?_,?_⟩
  · have hα : (H:ℝ)^α ≤ deltaH H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*deltaH H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := MX85.room f
    change _ ≤ deltaH H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ deltaH H*q),
      show 0 ≤ deltaH H*q*b by positivity]

end

-- Specialization of Actual51 to the merged-axis region.
section
open MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem actual (f : Frame H i d) (a : Joint H i X R j v r) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) {k : ℕ} (hk : k ∈ ks H i r)
    {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    MX51.Data (physical H i X d j v r x k) (deltaH H) (Qs d).n := by
  let p := normalized H i X d j v r
  let z := Real.log (k*(j*v):ℕ)
  let N' := ((N H i).n:ℝ)
  let q := ((Qs d).n:ℝ)
  let m := ((M H i).n:ℝ)
  have hq : 0 < q := by unfold q; exact_mod_cast (Qs d).pos
  have hh (y : ℝ) (hy : (physical H i X d j v r x k).f y ≠ 0) :
      (q < 2*y ∧ y ≤ 5*q) ∧ (q < 2*(y+p.step z) ∧ y+p.step z ≤ 5*q) :=
    main_support H i X d j v r x.1 x.2 z y hy
  refine ⟨fun y hy => ⟨by linarith [(hh y hy).1.1], (hh y hy).1.2⟩,?_⟩
  by_cases he : (physical H i X d j v r x k).f = 0
  · exact Or.inl he
  right
  have hu : ∃ y, (physical H i X d j v r x k).f y ≠ 0 := Function.ne_iff.mp he
  obtain ⟨y,hy⟩ := hu
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hh y hy
  have hs : |p.step z/q| ≤ 16 := by
    rw [abs_le,le_div_iff₀ hq,div_le_iff₀ hq]
    constructor <;> linarith
  have hp := (MX50.span hk).1.1
  have hj : 0 < j := by have := a.a.big; omega
  have hv : 0 < v := by have := a.b.big; omega
  have hl : p.left z = (k:ℝ)*j := by
    change Real.exp (Real.log (k*(j*v):ℕ))/v = _
    rw [Real.exp_log (by positivity)]; push_cast; field_simp
  have ht : p.right z = (k:ℝ)*v := by
    change Real.exp (Real.log (k*(j*v):ℕ))/j = _
    rw [Real.exp_log (by positivity)]; push_cast; field_simp
  refine ⟨par (p.left z/N') (r*q/N') (p.step z/q) ((m*x.1/q)/deltaH H) ((m*x.2/q)/deltaH H)
    ((x.1*X/q/p.left z)/deltaH H) ((x.2*X/q/p.right z)/deltaH H),?_,?_⟩
  · obtain ⟨_,ha,_,hb⟩ := in_plane hx
    rw [hl,ht]
    obtain ⟨h₅,h₆,h₇⟩ := params f a.a hX hk ha
    obtain ⟨_,h₈,h₉⟩ := params f a.b hX hk hb
    exact par_mem h₅ (phase_r hr) hs h₆ h₈ h₇ h₉
  · intro t
    rw [pulse_eq _ _ _ _ _ _ _ _ _ (lt_of_lt_of_le zero_lt_one (t_onew f))]
    change p.main x.1 x.2 z t = _
    rw [show p.main x.1 x.2 z t = _ from main_wave H i X d j v r x.1 x.2 z t f.location.1]
    change (one.bump ((p.left z+r*t)/N'):ℂ) *
      MX49.wave _ _ _ _ (t/q) ((t+p.step z)/q) = _
    rw [add_div t,show (p.left z+r*t)/N' = p.left z/N'+r*q/N'*(t/q) by
      rw [add_div];congr 1;field_simp]

end

-- Specialization of Period51 to the merged-axis region.
section
open MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem ceiling_le (f : Frame H i d) (a : Joint H i X R j v r)
    {k : ℕ} (hk : k ∈ ks H i r) :
    ((k*j*v:ℕ):ℝ) ≤ ceiling H i ∧ k*j*v ≤ H^8 := by
  have h : k*j*v ≤ 20*(K H i).n*(J H i)^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (MX50.span hk).1.2 a.a.span.2.2.le)
      a.b.span.2.2.le).trans (by unfold J;apply le_of_eq;ring)
  refine ⟨by unfold ceiling;exact_mod_cast h, h.trans ?_⟩
  have hh : 20 ≤ H^5 := (show 20 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left f.big _)
  have hl : (K H i).n*J H i ≤ H^2 := (scales f).2
  calc
    _ = 20*((K H i).n*J H i)*J H i := by ring
    _ ≤ H^5*H^2*H := Nat.mul_le_mul (Nat.mul_le_mul hh hl) (Jle f)
    _ = _ := by ring

theorem period (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (hu : MXB72.Uniform H)
    (a : Joint H i X R j v r) (hX : X < 2*H) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    {k : ℕ} (hk : k ∈ ks H i r) {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    ‖a.other d x k‖ ≤ MXB72.per H i := by
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have hh := t_onew f
  have ht : 0 ≤ deltaH H := by linarith
  have hb : ∀ y, ‖𝓕 (physical H i X d j v r x k).f y‖ ≤ deltaH H^3*(Qs d).n := by
    intro y
    apply (raw_mass f.location.1 _ _ _ _ _).trans
    exact mul_le_mul_of_nonneg_right (hu.1.trans (le_self_pow₀ hh (by decide))) hq.le
  have hm := hu.2 _ _ hq (actual f a hX hr hk hx)
  apply (MX51.full w hq (by positivity) hb hm (g:=k*j) (v:=v) (a.lane hk).hb
    (a.lane hk).hv a.inverse.choose (MX50.sign X j v x)).trans
  obtain ⟨hc,hcl⟩ := ceiling_le f a hk
  have hd := hs _ hcl
  unfold MXB72.per
  gcongr

end
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem one_pair (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (a : Axes H i X j) (b : Axes H i X v) (R : ℕ) (r : ℤ) :
    |debitZ H i X d R (firstCut H i d) r j v| ≤
      unitCost H i d * (T H + if j = v then ((K H i).n:ℝ) else 0) := by
  have hp : 0 < j*v := Nat.mul_pos (lt_trans Nat.zero_lt_one a.big) (lt_trans Nat.zero_lt_one b.big)
  apply (once ..).trans
  let U := firstCut H i d
  have h : (plane U).card = (2*U)^2 := by rw [plane,card_product,Tile.card_freq,sq]
  unfold unitCost
  have h' : (2*(firstCut H i d:ℝ))^2 = ((plane U).card:ℝ) := by rw [h]; push_cast; rfl
  rw [h',mul_assoc (factor ..),mul_assoc (factor ..),mul_assoc ((plane U).card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (fpos ..)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hm
  by_cases he : j = v
  · rw [if_pos he]
    apply (col_same x f.location.1 hp).trans
    have ht : 0 ≤ T H := by unfold T; positivity
    gcongr
    · norm_num
    · exact le_add_of_nonneg_left ht
  rw [if_neg he,add_zero]
  have hz : 0 < (sign X j v x).natAbs := by
    simp only [sign,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.mul_pos (by have := f.big; omega) (discriminant f he a b hm)
  exact (col_any x f.location.1 hp hz).trans
    (mul_le_mul_of_nonneg_left (sign_card f hs hX a b hm) (by positivity))

end
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem t_one (f : Frame H i d) : 1 ≤ T H := one_le_rpow f.h.le (by norm_num)
theorem absorb (f : Frame H i d) : 2*(J H i:ℝ)*T H+2*(K H i).n ≤
    3*(T H)^2*(K H i).n := by
  have hj := f.jp
  have hk := (K H i).pos
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have h : (J H i:ℝ) ≤ T H*(K H i).n := by
    unfold T
    rw [←logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_rpow hp hh.ne']
    have := f.Kl
    unfold ε at *
    linarith [f.Jh,f.box.jk]
  have ht := t_one f
  have hv := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ T H)
  have h₂ : 2 ≤ T H := by
    rw [T,←logb_le_iff_le_rpow hh (by norm_num)]
    exact f.tiny.trans (by unfold ε;norm_num)
  have hl := mul_le_mul_of_nonneg_right (show 2 ≤ (T H)^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) (K H i).n)
  linarith


end

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

theorem other_all (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (hu : MXB72.Uniform H)
    (a : Joint H i X R j v r) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    |MX50.factor H i d * (∑ x ∈ plane (firstCut H i d), ∑ k ∈ ks H i r,
      ((K H i).val k:ℂ)*a.other d x k).re| ≤ each H i d := by
  have hk : ((ks H i r).card:ℝ) ≤ 5*(K H i).n := by
    have hl := card_filter_le (K H i).span (fun k => k.Coprime r.natAbs)
    exact_mod_cast hl.trans (span_card (K H i))
  rw [abs_mul,abs_of_nonneg (fpos ..)]
  unfold each
  apply mul_le_mul_of_nonneg_left _ (fpos ..)
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _x ∈ plane (firstCut H i d), 5*(K H i).n*per H i)
  · apply sum_le_sum
    intro x hx
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _k ∈ ks H i r, per H i)
    · apply sum_le_sum
      intro k hm
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (shape_le _ _)).trans
        (period w f hs hu a hX hr hm hx)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hk (per_pos ..)
  rw [sum_const,nsmul_eq_mul,plane,card_product,Tile.card_freq]
  push_cast
  exact le_of_eq (by ring)

section
open MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50 MX52
open MeasureTheory
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem first_ratio {m q : ℕ} (f : Frame H i d) (p : Prep H m) (hq : q ≤ 5*(Qs d).n) :
    (1:ℝ)*q/((M H i).n*(firstCut H i d:ℝ)) ≤ (H:ℝ)^(-gain) := by
  have hh := zero_lt_one.trans f.h
  have hm := (M H i).pos
  have hu := f.first_info.1
  have h₁ : (1:ℝ) ≤ firstCut H i d := by exact_mod_cast hu
  have h₂ : (Qs d).n*(H:ℝ)^α/(M H i).n < (firstCut H i d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ (by positivity)).mp h₂
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(H:ℝ)^α)
  calc
    _ ≤ 5*((Qs d).n*(H:ℝ)^α) := by
      rw [←mul_assoc,one_mul];gcongr;exact_mod_cast hq
    _ ≤ 10*((M H i).n*(firstCut H i d:ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (M H i).n)]
    _ ≤ (H:ℝ)^gain*((M H i).n*(firstCut H i d:ℝ)) := by gcongr;exact p.2.1
    _ = _ := by rw [mul_right_comm ((H:ℝ)^(-gain)),←rpow_add hh,show -gain+α = gain by unfold gain;ring]

end

-- Specialization of Single52 to the merged-axis region.
section
open MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
variable {m : ℕ}
theorem first_fee {q : ℕ} (f : Frame H i d) (p : Prep H m) (hl : 0 < q) (hq : q ≤ 5*(Qs d).n) :
    highFee (M H i).test q (firstCut H i d) m * Z ≤ firstLoss H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hu := f.first_info.1
  have hl' : (1:ℝ) ≤ q := by exact_mod_cast hl
  have hq' : (q:ℝ) ≤ (H:ℝ)^3 := by
    have hr := (logb_le_iff_le_rpow hh (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)).mp
      (le_trans f.q.2 (by unfold ε;norm_num : (1:ℝ)/2+2*ε ≤ 1))
    rw [rpow_one] at hr
    have hb : (4:ℝ) ≤ H := by exact_mod_cast f.big
    have ht : (5:ℝ) ≤ (H:ℝ)^2 := le_trans (by norm_num : (5:ℝ) ≤ 4^2) (by gcongr)
    rw [show (H:ℝ)^3 = (H:ℝ)^2*H by ring]
    apply le_trans (by exact_mod_cast hq : (q:ℝ) ≤ 5*(Qs d).n)
    gcongr
  have he := exact_mass (M H i) (m+2)
  have ha := derivMass_nonneg one.test (m+2)
  have hz := Z_nonneg
  have hm : ((M H i).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (M H i).pos)
  have hb := fee_nonneg (M H i).test (by positivity : 0 < (q:ℝ))
    (by positivity : 0 < (firstCut H i d:ℝ)) m
  have hg := first_ratio f p hq
  have hc := p.2.2
  have hn : (10000000000000:ℝ) ≤ m := by exact_mod_cast p.1
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl') hz)
  apply le_trans (telescope (M H i).test (L:=1) (Q:=(M H i).n) (C:=derivMass one.test (m+2))
    m (by positivity) (by positivity) (by rw [one_pow,mul_one,he]))
  apply le_trans (b:=(H:ℝ)*((H:ℝ)^3)^2*1*1^2*((H:ℝ)^(-gain))^m)
  · gcongr ?_ * ?_^2 * ?_ * _ * ?_^m
  rw [show (H:ℝ)*((H:ℝ)^3)^2*1*1^2 = (H:ℝ)^7 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold gain α;push_cast;linarith


end
end MX85
