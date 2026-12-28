import Scales57
import Period57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX52
variable {m : ℕ} {e : ℤ × ℕ}
theorem sharp_params (f : Frame H i d) (hi : Good H i) (htight : Tight H) (a : Axes H i X j) (hX : X < 2*H)
    {k : ℕ} (hk : k ∈ ks H i r) {l : ℤ} (hl : l.natAbs ≤ firstCut H i d) :
    let q := ((Qs d).n:ℝ)
    let b := (k:ℝ)*j
    |b/(N H i).n| ≤ 16 ∧
    |((M H i).n*l/q)/MX52.osc H| ≤ 16 ∧ |(l*X/q/b)/MX52.osc H| ≤ 16 := by
  intro q b
  have ht := one_osc f
  have hp : 0 < MX52.osc H := by linarith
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
  · have hα : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f hi htight
    change _ ≤ MX52.osc H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ MX52.osc H*q),
      show 0 ≤ MX52.osc H*q*b by positivity]

section
open MX51
theorem sharp_actual (f : Frame H i d) (hi : Good H i) (htight : Tight H) (a : Joint H i X R j v r) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) {k : ℕ} (hk : k ∈ ks H i r)
    {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    MX51.Data (physical H i X d j v r x k) (MX52.osc H) (Qs d).n := by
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
  refine ⟨par (p.left z/N') (r*q/N') (p.step z/q) ((m*x.1/q)/MX52.osc H) ((m*x.2/q)/MX52.osc H)
    ((x.1*X/q/p.left z)/MX52.osc H) ((x.2*X/q/p.right z)/MX52.osc H),?_,?_⟩
  · obtain ⟨_,ha,_,hb⟩ := in_plane hx
    rw [hl,ht]
    obtain ⟨h₅,h₆,h₇⟩ := sharp_params f hi htight a.a hX hk ha
    obtain ⟨_,h₈,h₉⟩ := sharp_params f hi htight a.b hX hk hb
    exact par_mem h₅ (phase_r hr) hs h₆ h₈ h₇ h₉
  · intro t
    rw [pulse_eq _ _ _ _ _ _ _ _ _ (lt_of_lt_of_le zero_lt_one (one_osc f))]
    change p.main x.1 x.2 z t = _
    rw [show p.main x.1 x.2 z t = _ from main_wave H i X d j v r x.1 x.2 z t f.location.1]
    change (one.bump ((p.left z+r*t)/N'):ℂ) *
      MX49.wave _ _ _ _ (t/q) ((t+p.step z)/q) = _
    rw [add_div t,show (p.left z+r*t)/N' = p.left z/N'+r*q/N'*(t/q) by
      rw [add_div];congr 1;field_simp]

end
theorem ratio (a : Pair H i X R (firstCut H i d) j v r)
    {b : ℝ} (h : Scales57 H i X d (firstCut H i d) j v (nextCut H i d j v) r b)
    (hg : Gap H) {k : ℕ} (hk : k ∈ ks H i r) :
    MX52.osc H*(k*j*v:ℕ)/((Qs d).n*(2:ℝ)^nextCut H i d j v) ≤ (H:ℝ)^(-γ) := by
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have hc : ((k*j*v:ℕ):ℝ) ≤ 5*Tile.C H i j v := by
    unfold Tile.C
    rw [Nat.mul_assoc,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (MX50.span hk).1.2) (by positivity)
  have hh := (div_lt_iff₀ hq).mp (cut_pair a h).2.1
  have ht : 0 ≤ Tile.C H i j v := by unfold Tile.C;positivity
  have ho : 0 ≤ MX52.osc H := by unfold MX52.osc;positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  calc
    _ ≤ 2*(MX52.osc H*(5*Tile.C H i j v)) := by gcongr
    _ = 10*MX52.osc H*Tile.C H i j v := by ring
    _ ≤ (H:ℝ)^(-γ)*(H:ℝ)^β*Tile.C H i j v := mul_le_mul_of_nonneg_right hg ht
    _ = (H:ℝ)^(-γ)*(Tile.C H i j v*(H:ℝ)^β) := by ring
    _ ≤ (H:ℝ)^(-γ)*(2*(2:ℝ)^nextCut H i d j v*(Qs d).n) := by gcongr
    _ = _ := by ring
theorem physical_tail (f : Frame H i d) (hi : Good H i) (sp : SpecSide f.z f.b) (hu : Ready H m)
    (a : Tile H i X R (firstCut H i d) j v r e) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    {l k : ℕ} (hl : l ∈ dets (firstCut H i d) j v e) (hk : k ∈ ks H i r) :
    (a.track d).tail (nextCut H i d j v) m l k ≤ MX52.loss H := by
  have hJ : Joint H i X R j v r := ⟨a.left,a.right,a.div,a.far,a.small⟩
  have hp := (mem_filter.mp (picks hl).1).1
  have hd := sharp_actual f hi hu.1 hJ hX hr hk hp
  have hq : (1:ℝ) ≤ (Qs d).n := by exact_mod_cast (Qs d).pos
  have hc : (0:ℝ) < (k*j*v:ℕ) := by have := (MX50.span hk).1.1;have := a.positive; rw [Nat.mul_assoc];positivity
  have ht : ((k*j*v:ℕ):ℝ) ≤ (H:ℝ)^8 := by exact_mod_cast (MX57.ceiling_le f hJ hk).2
  have hh := f.full hi sp hx hX a.toPair hr
  have hg := ratio a.toPair hh hu.2.1 hk
  obtain ⟨_,_,hm,C,hC,hz,he⟩ := hu
  have hm' := he _ (one_osc f) (zero_lt_one.trans_le hq) hd
  have ho : MX52.osc H ≤ (H:ℝ) := by
    unfold MX52.osc
    exact (Real.rpow_le_rpow_of_exponent_le f.h.le (by unfold θ β;norm_num : θ ≤ 1)).trans
      (rpow_one _).le
  have h₁ : 0 ≤ MX52.osc H := zero_le_one.trans (one_osc f)
  have h₂ : 0 ≤ Z := Z_nonneg
  have h₃ : ((Qs d).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  apply (telescope _ m hc (by positivity : 0 < (2:ℝ)^nextCut H i d j v) hm').trans
  apply le_trans _ (price_power hm f.h)
  gcongr ?_ * ?_^2 * ?_ * ?_^2 * ?_^m
theorem on_tag (f : Frame H i d) (hi : Good H i) (sp : SpecSide f.z f.b) (hu : Ready H m)
    (a : Tile H i X R (firstCut H i d) j v r e) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    |(a.track d).remainder (nextCut H i d j v) m| ≤
      ((shell (firstCut H i d) j v e).card:ℝ) * (5*(K H i).n*MX52.loss H) := by
  have ht := loss_pos H
  have he := (a.bin d).sum (fun _ => (1:ℂ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hn : (shell (firstCut H i d) j v e).card = (a.strip d).D.card := by exact_mod_cast he
  rw [hn,Track23.remainder]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _l ∈ (a.strip d).D, 5*(K H i).n*MX52.loss H)
  · apply sum_le_sum
    intro l hl
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _k ∈ (a.strip d).K, MX52.loss H)
    · apply sum_le_sum
      intro k hk
      by_cases hc : k.Coprime (a.strip d).r.natAbs
      · have hm : k ∈ ks H i r := mem_filter.mpr ⟨hk,hc⟩
        have hp : 0 < (a.strip d).P := Nat.lt_trans Nat.zero_lt_one a.positive
        rw [if_pos hc,abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (tail_abs a hm),
          show (a.strip d).φ.f (Real.log (k*(a.strip d).P:ℕ)) = ((K H i).val k:ℂ) from
            phi_value _ hp ((a.strip d).hk k hk)]
        exact (mul_le_of_le_one_left (tail_abs a hm) (shape_le _ _)).trans
          (physical_tail f hi sp hu a hx hX hr hl hm)
      rw [if_neg hc,abs_zero]; exact ht
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ht
    change (((K H i).span.card):ℝ) ≤ _
    exact_mod_cast span_card (K H i)
  rw [sum_const,nsmul_eq_mul]
theorem on_row (f : Frame H i d) (hi : Good H i) (sp : SpecSide f.z f.b) (hu : Ready H m)
    (hx : H ≤ X) (hX : X < 2*H) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    (D j v : ℕ) (b : ℝ) :
    |MX51.regularOnly H i X d D m b r j v - specOnly H i X d D b r j v| ≤ MX52.each H i d := by
  unfold MX51.regularOnly specOnly
  dsimp only
  by_cases hp : Pair H i X (radius H i d D) (firstCut H i d) j v r
  · rw [dif_pos hp,if_pos hp,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold MX52.each
    rw [←MX52.partition (firstCut H i d) j v,sum_mul,mul_sum]
    apply sum_le_sum
    intro e he
    rw [dif_pos he,←mul_sub,add_sub_cancel_right,abs_mul,abs_of_nonneg (fpos ..)]
    exact mul_le_mul_of_nonneg_left (on_tag f hi sp hu ⟨hp,he⟩ hx hX hr) (fpos ..)
  rw [dif_neg hp,if_neg hp,sub_zero,abs_zero]
  exact MX52.nonneg ..

end MX57
