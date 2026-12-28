import Single52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

variable {m : ℕ}
def lineCap (H i d : ℕ) : ℝ := (2*J H i * (5*(Qs d).n))*firstLoss H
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
def firstCap (H i d : ℕ) :=
  2*((400*rate H i d*(N H i).n*(K H i).n) * lineCap H i d^2)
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
end MX52A
