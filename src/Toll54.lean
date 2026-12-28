import Size54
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
open MX52 MX52A

theorem high_room (a : Room H) :
    5 * B ≤ (H:ℝ) ∧ 10 ≤ (H:ℝ) ∧ T H ≤ (H:ℝ) := by
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  have ht : T H ≤ (H:ℝ) := (rpow_le_rpow_of_exponent_le hp
      (by norm_num : (1:ℝ)/10000 ≤ 1)).trans (rpow_one _).le
  have hl := a.drift.trans ht
  have hn := (le_self_pow₀ a.oneL (by decide : 400 ≠ 0)).trans hl
  exact ⟨by nlinarith [a.mul,MX53.bp],by linarith [a.large],ht⟩

theorem pair_crude (f : Frame H i d) (a : Room H) :
    (((cell H i hw X κ).image inn).card:ℝ) ≤ (H:ℝ)^2 := by
  apply (pair_count f).trans
  rw [mul_comm 5,mul_assoc,sq]
  exact mul_le_mul (by exact_mod_cast (all_scales f a).2.1) (high_room a).1
    (by unfold B;positivity) (by positivity)

theorem qcrude (f : Frame H i d) (a : Room H) :
    ((block (Qs d).n).card:ℝ) ≤ (H:ℝ)^2 ∧
    ∀ q ∈ block (Qs d).n, ((units q).card:ℝ) ≤ (H:ℝ)^2 := by
  have ht : 5*((Qs d).n:ℝ) ≤ (H:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [(high_room a).2.1]) (by exact_mod_cast
      ((all_scales f a).1.trans (all_scales f a).2.1)) (by positivity) (by positivity)
  exact ⟨le_trans (by exact_mod_cast span_card (Qs d) :
    ((block (Qs d).n).card:ℝ) ≤ 5*(Qs d).n) ht,fun q h => le_trans (by
      rw [unit_card];exact_mod_cast ((Nat.totient_le q).trans (digits f h).2.2) :
      ((units q).card:ℝ) ≤ 5*(Qs d).n) ht⟩

theorem crude_center (f : Frame H i d) (a : Room H) {q : ℕ} (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H i hw X κ) q:ℂ)‖ ≤ (H:ℝ)^2 := by
  have hv := digits f h
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (pair_crude (hw:=hw) (X:=X) (κ:=κ) f a)
  apply le_trans (b:= ∑ _x ∈ (cell H i hw X κ).image inn, (1:ℝ))
  · apply sum_le_sum
    intro x _
    split
    · exact one_div_le_one_div_of_le (by norm_num) hp |>.trans (by norm_num)
    norm_num
  simp

end MX54
