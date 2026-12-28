import Compare52
import Rest52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

variable {m : ℕ}
theorem remaining_square (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H) (hu : LogRoom H)
    (hsav : Save H i d) (p : Prep H m) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :
    |square52 H i hw X κ hq d D m (bOf H i d)| ≤ 2*specCap H i d := by
  rw [two_mul]
  unfold square52
  exact (abs_add_le _ _).trans (add_le_add (spectral f hi hs hu hsav hx hX hw κ hq D)
    ((first_square f p hw κ hq X D).trans (absorb_first f)))

theorem bill_diff (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H) (hu : LogRoom H)
    (hsav : Save H i d) (p : Prep H m) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :
    |bill52 H i hw X κ hq d D m - billRest H i hw X κ hq d D| ≤ mid H i d := by
  unfold bill52 billRest mid
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_cancel_left,abs_of_nonneg (sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (sq_nonneg _)]
  rw [chosen_window H i hw X D hq d κ f.location.2.1]
  have hm := mult_le f hs hw X κ
  have hk := MX50.key_count (H:=H) (i:=i) (X:=X) (d:=d) hw κ hq (radius H i d D)
  have hz : 0 ≤ 2*specCap H i d := by unfold specCap volume52 specRow MX50.factor T; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (remaining_square f hi hs hu hsav p hx hX hw κ hq D) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul hk (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hz)
    (by positivity) (by unfold MX50.rate; positivity)

theorem outerRest {m : ℕ} (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H)
    (hu : LogRoom H) (hsav : Save H i d) (p : Prep H m) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (hw' : (W:ℝ) ≤ T H) (hq : ∀ q ∈ Q, 1 < q) (D t : ℕ) :
    |amount52 H i hw X hq d D m t - amountRest H i hw X hq d D t| ≤
    (H:ℝ)^(999/1000:ℝ) := by
  apply le_trans _ (expo f)
  unfold amount52 amountRest lastCap
  dsimp only
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,mul_assoc ((2*T H)^4) (2*(Qs d).n:ℝ)]
  apply roots
  apply gdiff (by positivity) (by unfold T; positivity) (sqrt_nonneg _)
  · change (({i} : Finset ℕ).card:ℝ)*(2*W)^4 ≤ _
    rw [card_singleton,Nat.cast_one,one_mul]
    gcongr
  · exact (show (((((lab H i).grid hw).prune X).good (Labels.lower H) t).card:ℝ) ≤
      (2*(W:ℝ))^4 by exact_mod_cast good_count H i hw X t).trans (by gcongr)
  · intro k _
    refine ⟨by unfold beta2; positivity,?_⟩
    exact mul_le_mul (q_count Q d) (beta_le f hs hw X k) (by unfold beta2; positivity) (by positivity)
  · exact fun k _ => bill_diff f hi hs hu hsav p hx hX hw k hq D

theorem rest_diff (B : ℝ) {m : ℕ} (hm : MX52.order ≤ m) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D, |price52 H hw X (moduli_gt H X B) D m -
        priceRest H hw X (moduli_gt H X B) D| ≤ (H:ℝ)^(9992/10000:ℝ) := by
  filter_upwards [divs,logs,prep hm,MX50.log_le,small B] with H hs hu p hlog hsm
  intro X hx hX W hw hw' D
  have hh := hsm.big
  have hp : (0:ℝ)<H := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨_,_,_,he,hq⟩ := hlog
  have ht : 0 ≤ T H := by unfold T; positivity
  have hT : T H * (T H * (H:ℝ)^(999/1000:ℝ)) = (H:ℝ)^(9992/10000:ℝ) := by
    unfold T
    rw [←rpow_add hp,←rpow_add hp]
    norm_num
  apply prefix_diff _ _ _ (by positivity)
  intro t _
  apply max_diff
  rw [←hT]
  apply sum_diff _ _ _ (by positivity) he
  intro i hi
  apply sum_diff _ _ _ (by positivity) (hq X B)
  intro d hd
  have hm : ∀ q ∈ moduli H X B, Thin H B q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := frame hsm hm (moduli_gt H X B) hi hd
  exact outerRest f hi hs hu (actual_saving hsm hm (moduli_gt H X B) hi hd) p hx hX hw hw' (moduli_gt H X B) D t



end MX52A
