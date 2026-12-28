import Bound52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

variable {m : ℕ}
theorem tail_abs (a : Tile H i X R (firstCut H i d) j v r e)
    {l k : ℕ} (hk : k ∈ ks H i r) :
    0 ≤ (a.track d).tail (nextCut H i d j v) m l k := by
  apply mul_nonneg _ Z_nonneg
  apply mul_nonneg _ (Nat.cast_nonneg _)
  have h := (MX50.span hk).1.1
  have hj := (a.strip d).hj
  have hv := (a.strip d).hv
  exact fee_nonneg _ (by positivity) (by positivity) _

theorem on_tag (f : Frame H i d) (hi : i ∈ indices H) (hu : Ready H m)
    (a : Tile H i X R (firstCut H i d) j v r e) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    |(a.track d).remainder (nextCut H i d j v) m| ≤
      ((shell (firstCut H i d) j v e).card:ℝ) * (5*(K H i).n*loss H) := by
  have ht := loss_pos H
  have he := (a.bin d).sum (fun _ => (1:ℂ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hn : (shell (firstCut H i d) j v e).card = (a.strip d).D.card := by exact_mod_cast he
  rw [hn,Track23.remainder]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _l ∈ (a.strip d).D, 5*(K H i).n*loss H)
  · apply sum_le_sum
    intro l hl
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _k ∈ (a.strip d).K, loss H)
    · apply sum_le_sum
      intro k hk
      by_cases hc : k.Coprime (a.strip d).r.natAbs
      · have hm : k ∈ ks H i r := mem_filter.mpr ⟨hk,hc⟩
        have hp : 0 < (a.strip d).P := Nat.lt_trans Nat.zero_lt_one a.positive
        rw [if_pos hc,abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (tail_abs a hm),
          show (a.strip d).φ.f (Real.log (k*(a.strip d).P:ℕ)) = ((K H i).val k:ℂ) from
            phi_value _ hp ((a.strip d).hk k hk)]
        exact (mul_le_of_le_one_left (tail_abs a hm) (shape_le _ _)).trans
          (physical_tail f hi hu a hx hX hr hl hm)
      rw [if_neg hc,abs_zero]; exact ht
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ht
    change (((K H i).span.card):ℝ) ≤ _
    exact_mod_cast span_card (K H i)
  rw [sum_const,nsmul_eq_mul]

theorem partition (U j v : ℕ) :
    ∑ e ∈ tags U j v, ((shell U j v e).card:ℝ) = (2*(U:ℝ))^2 := by
  have he := sum_fiberwise_of_maps_to (s:=plane U) (t:=tags U j v)
    (fun _ hx => mem_image_of_mem (label j v) hx) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  apply he.trans
  rw [plane,card_product,Tile.card_freq];push_cast;ring
end MX52
