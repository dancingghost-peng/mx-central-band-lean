import Scale85
import Switch85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX52A MX52
open MXB72 (TinyDiv deltaH weightSq major major_pos reserve reserve_le offBound)
variable {H W X i d R l t : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ}
variable {hq : ∀ q ∈ Q, 1 < q} {e : Ax} {δ : Bool} {B : ℝ} {y : Four}


theorem projected (a : Align H i e δ) (hy : MX83.Setup H t B e y)
    (X l R : ℕ) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Valid H i X d R (shortAxis (MX84.cell H X e δ l hw κ))
      ((records (MX84.cover H X e δ l hw κ hq d) R).image Rec.r) := by
  refine ⟨fun _ hj => a.axis85 hy hj,?_⟩
  rintro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨hf,hb,_⟩ := MX84.rec84 (i:=(e,δ)) hx
  rw [a.n]
  exact ⟨hf,hb⟩

theorem volume85 {G : Finset ℤ} {S : Finset ℕ} (s : Valid H i X d R S G) :
    ((G ×ˢ (N H i).span ×ˢ (K H i).span).card:ℝ) ≤
    400*MX50.rate H i d*(N H i).n*(K H i).n := by
  rw [card_product,card_product]
  push_cast
  apply (mul_le_mul s.rcount
    (mul_le_mul (show ((N H i).span.card:ℝ) ≤ 5*(N H i).n by exact_mod_cast span_card _)
      (show ((K H i).span.card:ℝ) ≤ 5*(K H i).n by exact_mod_cast span_card _)
      (by positivity) (by positivity)) (by positivity) (mul_nonneg (by norm_num) (MX50.rpos ..))).trans
  exact le_of_eq (by ring)

variable {C : Finset Four} {G : Finset ℤ} {h : Cover C Q}
theorem first_line (f : Frame H i d) {m : ℕ} (p : Prep H m)
    (s : Valid H i X d R (shortAxis C) G)
    (qeq : h.qs = (Qs d).span.erase 1) (weq : h.ψ₀ = (Qs d).val) (z : Node) :
    |truncFee h (M H i).test R z m (firstCut H i d)| ≤ lineCap H i d := by
  let S := shortAxis C
  let A := (Qs d).span.erase 1
  have hc : ((choices S A R z).card:ℝ) ≤ (2*J H i : ℝ)*(5*(Qs d).n) := by
    have he : (choices S A R z).card ≤ S.card * (5*(Qs d).n) := by
      apply (card_filter_le _ _).trans
      rw [card_product]
      exact Nat.mul_le_mul_left _ ((card_le_card (erase_subset _ _)).trans (span_card _))
    apply (Nat.cast_le.mpr he).trans
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right s.jcount (by positivity)
  unfold truncFee
  rw [qeq,weq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _u ∈ choices S A R z, firstLoss H)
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
    rw [abs_of_nonneg (show 0 ≤ (Qs d).val u.2 from (Qs d).bump.nonneg)]
    exact (Qs d).bump.le_one
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by unfold firstLoss;positivity)

theorem weight_range (n k : MX48.Scale) (z : Node) : 0 ≤ weight49 n k z ∧ weight49 n k z ≤ 1 := by
  unfold weight49
  split
  · exact ⟨mul_nonneg n.bump.nonneg k.bump.nonneg,
      mul_le_one₀ n.bump.le_one k.bump.nonneg k.bump.le_one⟩
  simp

theorem trunc85 (f : Frame H i d) {m : ℕ} (p : Prep H m)
    (s : Valid H i X d R (shortAxis C) G)
    (qeq : h.qs = (Qs d).span.erase 1) (weq : h.ψ₀ = (Qs d).val) :
    2*(∑ z ∈ G ×ˢ (N H i).span ×ˢ (K H i).span, weight49 (N H i) (K H i) z *
      (truncFee h (M H i).test R z m (firstCut H i d))^2) ≤ firstCap H i d := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply le_trans (b:=∑ _ ∈ G ×ˢ (N H i).span ×ˢ (K H i).span, lineCap H i d^2)
  · apply sum_le_sum
    intro z _
    rw [←sq_abs (truncFee ..)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (weight_range _ _ _).2).trans
      (pow_le_pow_left₀ (abs_nonneg _) (first_line f p s qeq weq z) 2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (volume85 s) (sq_nonneg _)

/-- Only the modulus interval and its smooth weight enter a fixed Fourier column.
No replacement of the projected S, G or the original grid by an old grid is involved. -/
theorem transport (h : Cover C Q) {Q' : Finset ℕ}
    (qeq : h.qs = (Qs d).span.erase 1) (weq : h.ψ₀ = (Qs d).val)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q', 1 < q)
    (H i X R U : ℕ) (r : ℤ) (j v : ℕ) :
    (∑ z ∈ tags U j v, chunk h (M H i).test X R (N H i) (K H i) r j v (shell U j v z)) =
      paid (cover H i hw X κ hq d) R U r j v := by
  rw [paid_exact]
  simp only [chunk,cross23,gate23,single23,amp23,qeq,weq]
  rfl

theorem smooth_square (w : Weil42) (f : Frame H i d) (hs : TinyDiv H)
    (ht : Divs H) (hu : MXB72.Uniform H) (p : Prep H MX52.order) (hx : H ≤ X) (hX : X < 2*H)
    (s : Valid H i X d (radius H i d 400) (shortAxis C) G)
    (qeq : h.qs = (Qs d).span.erase 1) (weq : h.ψ₀ = (Qs d).val) (sm : Smooth h (M H i).test)
    {Q' : Finset ℕ} (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q', 1 < q) :
    enlarged h (M H i).test X (radius H i d 400) (G ×ˢ (N H i).span ×ˢ (K H i).span)
      (weight49 (N H i) (K H i)) ≤ major H i d := by
  have hp := f.first_info.1
  apply (trunc_sq h _ sm X (radius H i d 400) _ _ (fun z _ => (weight_range _ _ z).1)
    (by positivity : (0:ℝ)<firstCut H i d) MX52.order _ (freq_out _)).trans
  apply add_le_add _ (trunc85 f p s qeq weq)
  have eq := real_square h (M H i).test X (radius H i d 400) (N H i) (K H i) (firstCut H i d) G
  simp only [transport h qeq weq hw κ hq H i X] at eq
  have h₁ := congrArg Complex.re eq
  rw [Complex.ofReal_re] at h₁
  rw [h₁]
  exact joint_bound s w f hs ht hu hx hX hw κ hq

end MX85
