import RangeB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real
-- Specialization of First52 to the W region.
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

-- Specialization of Single52 to the W region.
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

-- Specialization of Line52 to the W region.
section
open MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
variable {m : ℕ}
theorem first_line (f : Frame H i d) (p : Prep H m) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (X R : ℕ) (t : Node) :
    |truncFee (cover H i hw X κ hq d) (M H i).test R t m (firstCut H i d)| ≤ lineCap H i d := by
  let S := shortAxis (cell H i hw X κ)
  let A := (Qs d).span.erase 1
  have hc : ((choices S A R t).card:ℝ) ≤ (2*J H i : ℝ)*(5*(Qs d).n) := by
    have he : (choices S A R t).card ≤ S.card * (5*(Qs d).n) := by
      apply (card_filter_le _ _).trans
      rw [card_product]
      exact Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans (span_card _))
    apply (Nat.cast_le.mpr he).trans
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (j_count ..) (by positivity)
  unfold truncFee
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _u ∈ choices S A R t, firstLoss H)
  · apply sum_le_sum
    intro u hu
    have hh := (mem_Icc.mp (mem_erase.mp (mem_product.mp (mem_filter.mp hu).1).2).2)
    have hp := (Qs d).pos
    have hl : 0 < u.2 := by omega
    have hb := first_fee f p hl hh.2
    have ht := f.first_info.1
    have hn := mul_nonneg (fee_nonneg (M H i).test (by positivity : 0 < (u.2:ℝ))
      (by positivity : 0 < (firstCut H i d:ℝ)) m) Z_nonneg
    unfold Z at hn
    rw [abs_mul,abs_abs,abs_of_nonneg hn]
    apply (mul_le_of_le_one_left hn _).trans hb
    rw [abs_of_nonneg (show 0 ≤ (cover H i hw X κ hq d).ψ₀ u.2 from (Qs d).bump.nonneg)]
    exact (Qs d).bump.le_one
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by unfold firstLoss;positivity)

theorem first_square (f : Frame H i d) (p : Prep H m) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (X D : ℕ) :
    let a := (MX49.plan H i hw X D hq d).a κ
    |2*(∑ t ∈ a.T, a.W t * (truncFee (cover H i hw X κ hq d) (M H i).test
       (radius H i d D) t m (firstCut H i d))^2)| ≤ firstCap H i d := by
  rw [chosen_window H i hw X D hq d κ f.location.2.1]
  intro a
  have hc : (a.T.card:ℝ) ≤ 400*rate H i d*(N H i).n*(K H i).n := by
    change (((_ ×ˢ (N H i).span ×ˢ (K H i).span).card):ℝ) ≤ _
    rw [card_product,card_product]
    push_cast
    apply (mul_le_mul (r_count (H:=H) (X:=X) (i:=i) (d:=d) hw κ hq (radius H i d D))
      (mul_le_mul (show ((N H i).span.card:ℝ) ≤ 5*(N H i).n by exact_mod_cast span_card _)
        (show ((K H i).span.card:ℝ) ≤ 5*(K H i).n by exact_mod_cast span_card _)
        (by positivity) (by positivity)) (by positivity) (mul_nonneg (by norm_num) (rpos ..))).trans
    exact le_of_eq (by ring)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _t ∈ a.T, lineCap H i d^2)
  · apply sum_le_sum
    intro t ht
    have h : a.W t ≤ 1 := by
      change (N H i).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (K H i).val t.2.2 else 0) ≤ 1
      split
      · exact mul_le_one₀ (N H i).bump.le_one (K H i).bump.nonneg (K H i).bump.le_one
      simp
    rw [abs_mul,abs_of_nonneg (a.pos t ht),abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (mul_le_of_le_one_left (sq_nonneg _) h).trans
      (pow_le_pow_left₀ (abs_nonneg _) (first_line f p hw κ hq X _ t) 2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end

-- Specialization of Paired53 to the W region.
section
open MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem paired_le (f : Frame H i d) (hX : X < 2*H) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    ‖paired (cover H i hw X κ hq d) (M H i).test X (fun q u v => near q R u v)‖ ≤ fee H R := by
  let C := cell H i hw X κ
  let h := cover H i hw X κ hq d
  let S := (C.image inn).image times
  have hc : ∀ n ∈ S, 1 < n ∧ n.Coprime X := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact ⟨(live ha).1,(live ha).2.1⟩
  have hs : S ⊆ (N H i).span := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact (inner_span ha).1.1
  have ha : h.qs ⊆ (Qs d).span := erase_subset _ _
  have hu := linear_total (M H i) (N H i) (Qs d) S h.qs hX (volume f) hc hs ha
  have hb := zero_le_one.trans bp
  unfold paired fee
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) (by positivity))
  rw [mul_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hh
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (shape_le (Qs d) q)).trans
  exact one_mod (M H i) h (MX48.smooth hq)
    (fun _ he => Nat.zero_lt_one.trans (live he).1) (fun _ he => inn_tau f he) X R hh

end

-- Specialization of Cap53 to the W region.
section
open MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem fee_le (f : Frame H i d) (a : Room H) (hd : 400 ≤ D) (hr : R ≤ radius H i d D) :
    fee H R ≤ nearCap H i d := by
  have hl := a.pos
  have ht := radius_bound f a hd hr
  have hb : 3*B^2 ≤ logScale H := by linarith [a.mul,sq_nonneg B]
  have hu := arithmetic a
  have hp := zero_le_one.trans bp
  unfold nearCap fee
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (logScale H)^10)
  calc
    _ ≤ (B*(2*(R:ℝ)+1)) * (B * ((H:ℝ)*(logScale H)^9)) * (logScale H)^390 * (logScale H)^10 := by gcongr
    _ = (H:ℝ)*(logScale H)^9 * B^2 * ((2*(R:ℝ)+1)*(logScale H)^400) := by ring
    _ ≤ (H:ℝ)*(logScale H)^9 * B^2 * (3*rate H i d) := by gcongr
    _ = (H:ℝ)*rate H i d*(logScale H)^9 * (3*B^2) := by ring
    _ ≤ (H:ℝ)*rate H i d*(logScale H)^9 * logScale H := by have := rpos H i d;gcongr
    _ = _ := by ring

theorem bill_le (f : Frame H i d) (a : Room H) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (hd : 400 ≤ D) :
    |billRest H i hw X κ hq d D - bill53 H i hw X κ hq d| ≤ nearCap H i d := by
  unfold billRest bill53
  dsimp only
  rw [add_sub_cancel_left,abs_of_nonneg (norm_nonneg _)]
  exact (paired_le f hX hw κ hq _).trans (fee_le f a hd le_rfl)

end

end MXB72

