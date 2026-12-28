import Absolute
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000


namespace Lattice
variable {b : Scale} {P d e N L : ℕ} {a : ℤ} {ι : Type}
    {K : ℝ → ℂ} {C : ℝ} (f : Lattice b P d e a ι)

theorem finite_tail (h : BK K C) (p q : Test) (g : RangeData b P d e N L)
    (J : ℕ) (F : Finset ι) (ht : ∀ i ∈ F, J ≤ f.shell i) :
    ∑ i ∈ F, ‖f.output K p q i‖ ≤
    2 * rate b d P N L (testCost p q C) * (1/2:ℝ)^J := by
  let n := F.sup f.shell + 1
  have hs (i : ι) (hi : i ∈ F) : f.shell i - J ∈ range n :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (le_sup hi)))
  rw [← sum_fiberwise_of_maps_to hs (fun i => ‖f.output K p q i‖)]
  apply (sum_le_sum (s:=range n) (fun j _ => f.by_shell h p q g (J+j)
    (F.filter (fun i => f.shell i - J = j)) (by
      intro i hi
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      have := ht i hm
      omega))).trans
  simp only [pow_add,← mul_sum]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le n) ?_).trans (le_of_eq (by ring))
  have := cost_pos p q C
  have := b.hR
  unfold rate Scale.fee
  positivity

theorem absolute_tail (h : BK K C) (p q : Test) (g : RangeData b P d e N L)
    (J : ℕ) :
    ∑' i, (if J ≤ f.shell i then ‖f.output K p q i‖ else 0) ≤
    2 * rate b d P N L (testCost p q C) * (1/2:ℝ)^J := by
  apply Real.tsum_le_of_sum_le
  · intro i; simp only [Pi.zero_apply]; split <;> positivity
  intro F
  rw [← sum_filter]
  exact f.finite_tail h p q g J _ fun _ hi => (mem_filter.mp hi).2
end Lattice
end MX18
