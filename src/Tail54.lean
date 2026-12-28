import Toll54
import Split54
import Row54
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

variable {q : ℕ} {Q : Finset ℕ}

theorem mix_bound (f : Frame H i d) (a : Room H) (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖mixY (cell H i hw X κ) q y‖ ≤ 3*(H:ℝ)^4 := by
  have h := crude_center (X:=X) (hw:=hw) (κ:=κ) f a hq
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_filter_le ((cell H i hw X κ).image inn)
    (fun t => times t % q = y%q))
  have he : ((hits (cell H i hw X κ) q y).card:ℝ) ≤ (H:ℝ)^2 :=
    hc.trans (pair_crude f a)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (b:=((H:ℝ)^2)^2+2*H^2*((H:ℝ)^2))
  · gcongr
  exact le_of_eq (by ring)

theorem inner_tail (c : Context H i d X) (hw : 0 < W) (κ : Key)
    (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖((Qs d).val q:ℂ)*high X q y (M H i).test * mixY (cell H i hw X κ) q y -
      ∑ h ∈ modes54 H i d, atom (Qs d) (M H i) (cell H i hw X κ) X h q y‖ ≤
    firstLoss H*(3*(H:ℝ)^4) := by
  obtain ⟨f⟩ := c.geom
  have hq' := digits f hq
  have hp : 0 < q := by omega
  have hu := f.first_info.1
  have he := (first_cut (M H i).test hp X y (by positivity : 0 < (firstCut H i d:ℝ))
    MX52.order _ (freq_out _)).trans (first_fee f c.prep hp hq'.2.2)
  have hsub : partialHigh X q y (M H i).test (frequencies (firstCut H i d)) =
      ∑ h ∈ modes54 H i d, freqTerm (M H i).test q (root X q y) h := by
    have h₀ (S : Finset ℤ) : S.erase 0 = S.filter (fun h => h ≠ 0) := by
      ext; simp [and_comm]
    simp only [partialHigh,modes54,h₀]
    rw [sum_filter]
    apply sum_congr rfl
    intro h _
    by_cases hz : h = 0 <;> simp [hz]
  simp only [atom,←sum_mul,←mul_sum,←hsub,←sub_mul,←mul_sub,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (shape_le (Qs d) q)).trans he)
    (mix_bound f c.ok hq y) (norm_nonneg _) (by unfold firstLoss;positivity)

theorem tail (c : Context H i d X) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H i hw X κ hq d) (M H i).test X -
      ∑ h ∈ modes54 H i d, single (Qs d) (M H i) (cell H i hw X κ) X h‖ ≤ 1 := by
  obtain ⟨f⟩ := c.geom
  have hc := qcrude f c.ok
  have hx := f.h
  have hp := zero_lt_one.trans hx
  rw [corr_expand (Qs d) _ _ _ (real_block f) rfl]
  unfold single
  rw [sum_comm (s:=modes54 H i d),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have ht : 0 ≤ firstLoss H*(3*(H:ℝ)^4) := by unfold firstLoss;positivity
  apply le_trans (b:=(H:ℝ)^2*(H^2*(firstLoss H*(3*(H:ℝ)^4))))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc.1 (by positivity :
      0 ≤ (H:ℝ)^2*(firstLoss H*(3*(H:ℝ)^4))))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro q hq'
    rw [sum_comm (s:=modes54 H i d),←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc.2 q hq') ht)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun y _ => inner_tail c hw κ hq' y)
  have hh := (high_room c.ok).2.1
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  nlinarith [le_self_pow₀ hx.le (by decide : 32 ≠ 0)]

end MX54
