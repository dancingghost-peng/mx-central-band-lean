import Range57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real
-- Specialization of Debit50 to the direct T region.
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

-- Specialization of Both50 to the direct T region.
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem take_le (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (diag : Bool) (m : ℕ) (b : ℝ) :
    |takeFee diag H i hw X κ hq d D m b r j v| ≤
      unitCost H i d * (T H + if j = v then 2*((K H i).n:ℝ) else 0) := by
  have h := one_pair f hs hx hX (axis hj) (axis hv) (radius H i d D) r
  have hu := upos H i d
  unfold takeFee
  split
  · rename_i he
    obtain ⟨_,rfl⟩ := he
    have hh := rs_info f.location.2.1 hr
    have a : Joint H i X (radius H i d D) j j r :=
      ⟨axis hj,axis hj,by simp,hh.1,hh.2⟩
    have ha := diag_rest a f.location.1 hw κ hq (nextCut H i d) m b
    unfold MX50.rest at ha
    rw [if_pos rfl] at h ⊢
    rw [abs_le] at ha h ⊢
    constructor <;> linarith
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ hu
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (K H i).n]

end

-- Specialization of Rate50 to the direct T region.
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

theorem v_sum (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (diag : Bool) (m : ℕ) (b : ℝ)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r) :
    ∑ v ∈ shortAxis (cell H i hw X κ), |takeFee diag H i hw X κ hq d D m b r j v| ≤
      unitCost H i d * (3*(T H)^2*(K H i).n) := by
  have ht := t_one f
  apply (sum_le_sum fun v hv => take_le f hs hx hX hr hj hv diag m b).trans
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hj]
  apply mul_le_mul_of_nonneg_left _ (upos ..)
  exact (add_le_add (mul_le_mul_of_nonneg_right (j_count H i hw X κ) (by linarith : 0 ≤ T H)) le_rfl).trans (absorb f)

theorem z_le (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) (diag : Bool) (m : ℕ) (b : ℝ) :
    |squareZ diag H i hw X κ hq d D m b| ≤ zBound H i d := by
  let R := radius H i d D
  unfold squareZ
  dsimp only
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have tr {ι : Type} (A : Finset ι) (w : ι → ℝ) : |∑ i ∈ A, w i| ≤ ∑ i ∈ A, |w i| :=
    abs_sum_le_sum_abs w A
  apply (mul_le_mul_of_nonneg_left ((tr _ _).trans
    (sum_le_sum (fun _ _ => (tr _ _).trans (sum_le_sum fun _ _ => tr _ _)))) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr =>
    sum_le_sum (fun j hj => v_sum f hs hx hX hj diag m b hr))) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [sum_const,nsmul_eq_mul]
  have h := upos H i d
  rw [zBound,mul_assoc (2:ℝ) _ (2*J H i:ℝ),mul_assoc (2:ℝ),mul_assoc (16*rate H i d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (r_count (H:=H) (X:=X) (i:=i) (d:=d) hw κ hq R)
    (mul_le_mul_of_nonneg_right (j_count H i hw X κ) (by positivity)) (by positivity)
    (mul_nonneg (by norm_num) (rpos ..))) (by norm_num)

end

-- Specialization of Residual50 to the direct T region.
section
open MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}
theorem joint_of_mem (f : Frame H i d)
    (hr : r ∈ (records (cover H i hw X κ hq d) R).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (hd : r ∣ (j:ℤ)-v) : Joint H i X R j v r :=
  ⟨axis hj,axis hv,hd,(rs_info f.location.2.1 hr).1,(rs_info f.location.2.1 hr).2⟩

end


end MX57
