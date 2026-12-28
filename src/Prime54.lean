import Pivot54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

/-- Siegel-Walfisz only on intervals of primes, with a polynomial-sized
integer of excluded prime divisors. No products or residue variances. -/
def PrimeSW (H : ℕ) := ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ (logScale H)^400 →
    ∀ χ ∈ prim d, ∀ E : ℕ, 0 < E → E ≤ 50*H^2 →
    ∀ l u : ℕ, MX48.cut H < (l:ℝ) → l ≤ u → u ≤ 25*H →
    ‖∑ p ∈ (Icc l u).filter (fun p => p.Prime ∧ p.Coprime E), χ p‖ ≤
      (u:ℝ)/(logScale H)^404

def SW := ∀ᶠ H in atTop, PrimeSW H
theorem along (s : Finset Two) (b : Two) (χ : Ch d) :
    ∑ a ∈ s.filter (fun a => leftPair a=b), χ (times a) =
      χ (times b) * ∑ p ∈ rowP s b, χ p := by
  rw [rowP,sum_image,mul_sum]
  · apply sum_congr rfl
    intro t ht
    rw [←product t,(mem_filter.mp ht).2,Nat.cast_mul,map_mul]
  intro x hx y hy he
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact (restore x).symm.trans (by rw [ht,show pivot x = pivot y from he,restore])

theorem piece (sw : PrimeSW H) (a : Room H) (hE : 0 < X*v) (he : X*v ≤ 50*H^2)
    (hz : 5*(N H i).n ≤ 25*H) (hd : 2 ≤ d) (hu : (d:ℝ) ≤ (logScale H)^400)
    {χ : Ch d} (hχ : χ ∈ prim d) (b : Two) :
    ‖∑ t ∈ (allowed H i hw X κ v).filter (fun t => leftPair t=b), χ (times t)‖ ≤
      (5*((N H i).n:ℝ)/(logScale H)^404) * ((b.1:ℝ)⁻¹*(b.2:ℝ)⁻¹) := by
  let S := rowP (allowed H i hw X κ v) b
  rw [along,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  change ‖∑ p ∈ S, χ p‖ ≤ _
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let u := S.max' hs
    have hl : l ∈ S := min'_mem _ hs
    have hr : u ∈ S := max'_mem _ hs
    have hb : 0 < b.1 := Nat.zero_lt_one.trans (inn_info (mem_filter.mp (at_row hl).1).1).1.1
    obtain ⟨_,_,_,_,_,hc,hz'⟩ := row_facts hr
    have hy := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hc)).trans (hz'.trans hz)
    have hEq : S = (Icc l u).filter fun p => p.Prime ∧ p.Coprime (X*v) := by
      ext p
      rw [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨min'_le _ _ h,le_max' _ _ h⟩,(row_facts h).1,(row_facts h).2.2.1⟩,
        fun h => convex hl hr h.1.1 h.1.2 h.2.1 h.2.2⟩
    rw [hEq]
    apply (sw d hd hu χ hχ _ hE he l u (row_facts hl).2.1 (min'_le _ _ hr) hy).trans
    have hL := a.pos
    unfold times at hz'
    field_simp
    exact_mod_cast (by nlinarith : u*b.1*b.2 ≤ 5*(N H i).n)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (by positivity)

end MX54
