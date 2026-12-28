import Shape49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

namespace Tile
theorem card_freq (U : ℕ) : ((frequencies U).erase 0).card = 2*U := by
  rw [card_erase_of_mem (by simp [frequencies]),frequencies,Int.card_Icc]
  omega
theorem card_plane : (dets U j v e).card ≤ (2*U)^2 :=
  card_image_le.trans ((card_filter_le _ _).trans (by rw [plane,card_product,card_freq,sq]))

variable (a : Tile H i X R U j v r e)
include a
theorem residue {l : ℕ} (hl : l ∈ dets U j v e) :
    (pick U j v e l).1*v - (pick U j v e l).2*j = -e.1*(l:ℤ) := by
  have _ := a.sign
  obtain ⟨hx,hh⟩ := picks hl
  change Δ j v (pick U j v e l) = _
  rw [signed hx,hh]

theorem sparse :
    (dets U j v e).card ≤ 2*U*((2*2^e.2)/j+1) := by
  let T := ((frequencies U).erase 0) ×ˢ range (2*2^e.2/j+1)
  have ht : T.card = 2*U*((2*2^e.2)/j+1) := by
    unfold T
    rw [card_product,card_freq,card_range]
  rw [← ht]
  apply card_le_card_of_injOn (fun l => ((pick U j v e l).1,l/j))
  · intro l hl
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp (picks hl).1).1).1,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (a.bounds hl).2.2.1.le))⟩
  · intro l hl b hb hab
    obtain ⟨hh,hg⟩ := Prod.mk.inj hab
    have he := a.residue hl
    rw [hh] at he
    have hdiv : (j:ℤ) ∣ (l:ℤ)-b := by
      rcases a.sign with h|h
      · rw [h] at he
        have hu := a.residue hb
        rw [h] at hu
        exact ⟨(pick U j v e l).2 - (pick U j v e b).2,by linear_combination he - hu⟩
      · rw [h] at he
        have hu := a.residue hb
        rw [h] at hu
        exact ⟨(pick U j v e b).2 - (pick U j v e l).2,by linear_combination hu - he⟩
    have hh' : b%j = l%j := Nat.modEq_iff_dvd.mpr hdiv
    have hl' := Nat.mod_add_div l j
    have hb' := Nat.mod_add_div b j
    rw [hg] at hl'
    omega

theorem sparse_real :
    ((dets U j v e).card:ℝ) ≤ 2*U*(2*(2:ℝ)^e.2/j+1) := by
  have hj : 0 < j := by have := a.left.big; omega
  have h : (((2*2^e.2)/j:ℕ):ℝ) ≤ 2*(2:ℝ)^e.2/j := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (2*2^e.2) j
  refine (Nat.cast_le.mpr a.sparse).trans ?_
  push_cast
  gcongr
end Tile
end MX49
