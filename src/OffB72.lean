import ZeroB72
import PeriodB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

theorem other_all (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (hu : Uniform H)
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

def extra (H i d : ℕ) (r : ℤ) (j v : ℕ) :=
  if j ≠ v ∧ r ∣ (j:ℤ)-v then each H i d else 0

/-- Both coprime and shared columns use exactly the same period. -/
theorem paid_le (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (hu : Uniform H)
    (hX : X < 2*H)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ)) :
    (paid (cover H i hw X κ hq d) (radius H i d D) (firstCut H i d) r j v).re ≤
      takeFee true H i hw X κ hq d D 0 0 r j v + extra H i d r j v := by
  by_cases e : j = v
  · subst v
    have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j j r := fun h => h.diff rfl
    simp only [extra,ne_eq,not_true_eq_false,false_and,if_false,takeFee,and_self,if_true,
      ledger,dif_neg hn,add_zero,le_refl]
  have he : takeFee true H i hw X κ hq d D 0 0 r j v =
      debitZ H i X d (radius H i d D) (firstCut H i d) r j v := if_neg (fun h => e h.2)
  rw [he]
  by_cases hr' : r ∣ (j:ℤ)-v
  · obtain ⟨y,hy,ey⟩ := mem_image.mp hr
    have hsz : r.natAbs*(Qs d).n ≤ 8*(N H i).n := ey ▸ (rec_info hy).2.1
    let a := joint_of_mem f hr hj hv hr'
    rw [a.nonzero f.location.1 hw κ hq,Complex.re_ofReal_mul,Complex.add_re,mul_add,
      extra,if_pos ⟨e,hr'⟩]
    apply add_le_add _ ((le_abs_self _).trans (other_all w f hs hu a hX hsz))
    unfold debitZ
    split
    · apply mul_le_mul_of_nonneg_left _ (fpos ..)
      let g := line H i X d j v r
      change (∑ x ∈ plane (firstCut H i d), g x).re ≤ _
      rw [←sum_fiberwise_of_maps_to (fun x h => mem_image_of_mem (label j v) h) g,Complex.re_sum]
      exact sum_le_sum fun _ _ => Complex.re_le_norm _
    exact le_rfl
  have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j v r := fun h => hr' h.div
  simp [paid,e,hr',debitZ,hn,extra]

def offBound (H i d : ℕ) := 2*((2*(J H i:ℝ))*((2*(J H i:ℝ))*(2*deltaH H*each H i d)))

theorem extra_le (f : Frame H i d) (hs : TinyDiv H) (X : ℕ) (κ : Key) (hw : 0 < W)
    (G : Finset ℤ) :
    let S := shortAxis (cell H i hw X κ)
    2*(∑ r ∈ G, ∑ j ∈ S, ∑ v ∈ S, extra H i d r j v) ≤ offBound H i d := by
  intro S
  have he := nonneg H i d
  have ht : 0 ≤ deltaH H := by unfold deltaH;positivity
  have hj : (S.card:ℝ) ≤ 2*J H i := j_count ..
  have one (j : ℕ) (h₁ : j ∈ S) (v : ℕ) (h₂ : v ∈ S) :
      ∑ r ∈ G, extra H i d r j v ≤ 2*deltaH H * each H i d := by
    by_cases e : j = v
    · simp only [extra,e,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
      positivity
    simp only [extra,e,ne_eq,not_false_eq_true,true_and,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (r_shared f hs (axis h₁) (axis h₂) e G) he
  unfold offBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ S, (2*(J H i:ℝ))*(2*deltaH H*each H i d))
  · apply sum_le_sum
    intro j h₁
    rw [sum_comm]
    apply (sum_le_sum (one j h₁)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hj (by positivity)

end MXB72

