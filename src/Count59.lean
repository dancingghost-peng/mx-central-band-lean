import Table59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

/-- The sign of r and all other labels live in the last coordinate. -/
def lanes (S : Finset ℕ) (R t : ℕ) :=
  ((S ×ˢ S).biUnion fun p => (({p} : Finset (ℕ × ℕ)) ×ˢ
    ((if p.1=p.2 then ∅ else ((p.1-p.2)+(p.2-p.1)).divisors) ×ˢ range t))) ∪
  (S.biUnion fun x => (({(x,x)} : Finset (ℕ × ℕ)) ×ˢ (Icc 1 R ×ˢ range t)))

theorem count_lanes (S : Finset ℕ) (R t : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x-y)+(y-x)).divisors.card ≤ t) :
    (lanes S R t).card ≤ S.card^2*(t*t)+S.card*(R*t) := by
  unfold lanes
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply (card_biUnion_le ..).trans
    rw [show S.card^2*(t*t) = ∑ _ ∈ S ×ˢ S, t*t by simp [sq]]
    apply sum_le_sum
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    split
    · simp
    · rename_i hn
      rw [card_product,card_singleton,one_mul,card_product,card_range]
      exact Nat.mul_le_mul_right _ (hd _ hx _ hy hn)
  · apply (card_biUnion_le ..).trans
    simp

theorem count_slots {I S : Finset ℕ} {R t : ℕ} {J T : ℝ}
    (j l a b : ℕ → ℕ)
    (inj : Set.InjOn (fun i => ((j i,l i),a i,b i)) I)
    (axes : ∀ i ∈ I, j i ∈ S ∧ l i ∈ S)
    (tags : ∀ i ∈ I, b i < t)
    (step : ∀ i ∈ I, 0 < a i ∧ a i ≤ R ∧ a i ∣ (j i-l i)+(l i-j i))
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x-y)+(y-x)).divisors.card ≤ t)
    (hs : (S.card:ℝ) ≤ 2*J) (hr : (R:ℝ) ≤ J)
    (ht : 4*(t:ℝ)^2+2*t ≤ T) :
    (I.card:ℝ) ≤ T*J^2 := by
  have he : I.card ≤ (lanes S R t).card := by
    apply card_le_card_of_injOn _ _ inj
    intro i hi
    obtain ⟨hj,hl⟩ := axes i hi
    obtain ⟨ha,hu,hb⟩ := step i hi
    have h := mem_range.mpr (tags i hi)
    by_cases eq : j i=l i
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨j i,hj,mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hu⟩,h⟩⟩⟩
      simp [eq]
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨(j i,l i),mem_product.mpr ⟨hj,hl⟩,
        mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨?_,h⟩⟩⟩
      rw [if_neg eq]
      exact Nat.mem_divisors.mpr ⟨hb,by omega⟩
  have hJ : 0 ≤ J := (Nat.cast_nonneg R).trans hr
  apply (Nat.cast_le.mpr (he.trans (count_lanes S R t hd))).trans
  push_cast
  apply le_trans (b:=(2*J)^2*((t:ℝ)*t)+2*J*(J*t))
  · gcongr
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (sq_nonneg J))

end MX59
