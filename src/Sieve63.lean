import Central63
open Finset
noncomputable section
namespace MX63
open Filter MX61 MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

namespace Central

/-- The upper truncation applies to the *same* q after changing quotient,
including e having common prime factors with v. -/
theorem upper {q v X n : ℕ} (h : X-n = q*v) (hv : 0 < v)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ q then (1:ℤ) else 0) ≤
    ∑ j ∈ range (2*k+1), (-1:ℤ)^j *
      (((P.powersetCard j).filter fun S => v*(∏ p ∈ S, p) ∣ X-n).card:ℤ) := by
  let T := P.filter fun p => p ∣ q
  have eq (j : ℕ) :
      ((P.powersetCard j).filter fun S => v*(∏ p ∈ S, p) ∣ X-n) = T.powersetCard j := by
    ext S
    rw [mem_filter,mem_powersetCard,mem_powersetCard,←switch h hv]
    constructor
    · rintro ⟨⟨hs,hj⟩,hd⟩
      exact ⟨fun p h' => mem_filter.mpr ⟨hs h',(dvd_prod_of_mem (fun p : ℕ => p) h').trans hd⟩,hj⟩
    rintro ⟨hs,hj⟩
    have sub : S ⊆ P := hs.trans (filter_subset _ _)
    exact ⟨⟨sub,hj⟩,Finset.prod_primes_dvd _ (fun p h' => (hp p (sub h')).prime)
      (fun p h' => (mem_filter.mp (hs h')).2)⟩
  have iff0 : (∀ p ∈ P, ¬ p ∣ q) ↔ T.card=0 := by
    rw [card_eq_zero]
    constructor
    · intro hf
      exact eq_empty_of_forall_notMem (fun p ht => (hf p (mem_filter.mp ht).1) (mem_filter.mp ht).2)
    intro ht p h' hd
    have : p ∈ T := mem_filter.mpr ⟨h',hd⟩
    rw [ht] at this
    exact notMem_empty p this
  simp_rw [eq,card_powersetCard,iff0]
  cases T.card with
  | zero =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp
  | succ m =>
    rw [Int.alternating_sum_range_choose_eq_choose, pow_mul]
    simp
end Central
end MX63
