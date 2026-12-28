import Kernel51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50


theorem sum_injective {Y : ℝ} (hy : 0 < Y) {c : ℕ} (hc : 0 < c)
    (S : Finset ℤ) (hs : ∀ n ∈ S, n ≠ 0) (hi : Set.InjOn Int.natAbs ↑S) :
    ∑ l ∈ S, (c.gcd l.natAbs:ℝ)*kern Y l.natAbs ≤ c.divisors.card := by
  have hp : ∀ n ∈ S.image Int.natAbs, 0 < n := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hn
    exact Int.natAbs_pos.mpr (hs l hl)
  simpa only [sum_image hi] using gcd_sum hy hc _ hp

theorem sum_signed {Y : ℝ} (hy : 0 < Y) {c : ℕ} (hc : 0 < c)
    (S : Finset ℤ) (hs : ∀ n ∈ S, n ≠ 0) :
    ∑ l ∈ S, (c.gcd l.natAbs:ℝ)*kern Y l.natAbs ≤ 2*c.divisors.card := by
  rw [←sum_filter_add_sum_filter_not S (fun l => 0 < l),two_mul]
  apply add_le_add
  all_goals
    apply sum_injective hy hc _ (fun n h => hs n (mem_filter.mp h).1)
    intro n hn m hm he
    have := (mem_filter.mp hn).2
    have := (mem_filter.mp hm).2
    omega

theorem both {Y B : ℝ} (hy : 0 < Y) (hb : 0 ≤ B) {c : ℕ} (hc : 0 < c) (f : ℤ → ℂ)
    (h : ∀ l : ℤ, l ≠ 0 → ‖f l‖ ≤ B*((c.gcd l.natAbs:ℝ)*kern Y l.natAbs)) :
    Summable (fun l : ℤ => if l = 0 then (0:ℂ) else f l) ∧
    ‖∑' l : ℤ, if l = 0 then (0:ℂ) else f l‖ ≤ B*(2*c.divisors.card) := by
  let g := fun l : ℤ => if l = 0 then (0:ℂ) else f l
  have hl (S : Finset ℤ) : ∑ l ∈ S, ‖g l‖ ≤ B*(2*c.divisors.card) := by
    have hz : ‖g 0‖ = 0 := by simp [g]
    have eq : (∑ l ∈ S, ‖g l‖) = ∑ l ∈ S.erase 0, ‖g l‖ := by
      by_cases hm : (0:ℤ) ∈ S
      · rw [← add_sum_erase S (fun l => ‖g l‖) hm,hz,zero_add]
      · rw [erase_eq_of_notMem hm]
    rw [eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_signed hy hc (S.erase 0) fun _ hl => (mem_erase.mp hl).1) hb)
    rw [mul_sum]
    apply sum_le_sum
    intro l hmem
    have he := (mem_erase.mp hmem).1
    simp only [g,if_neg he]
    exact h l he
  have ha := summable_of_sum_le (fun _ => norm_nonneg _) hl
  exact ⟨ha.of_norm,(norm_tsum_le_tsum_norm ha).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hl)⟩

end MX51
