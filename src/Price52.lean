import Exponent52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

theorem outer_difference {m₂ : ℕ} (f : Frame H i d) (hi : i ∈ indices H) (hs : Divs H)
    (hu : Ready H m₂) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (hw' : (W:ℝ) ≤ T H) (hq : ∀ q ∈ Q, 1 < q) (D m₁ t : ℕ) :
    |MX51.amount51 H i hw X hq d D m₁ m₂ t - amount52 H i hw X hq d D m₁ t| ≤
    (H:ℝ)^(-40:ℝ) := by
  apply le_trans _ (exponent f)
  unfold MX51.amount51 amount52 outerCap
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
  · exact fun k _ => bill_le f hi hs hu hx hX hw k hq D m₁

theorem price_difference (B : ℝ) {m₂ : ℕ} (hm₂ : order ≤ m₂) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D m₁, |MX51.price51 H hw X (moduli_gt H X B) D m₁ m₂ -
        price52 H hw X (moduli_gt H X B) D m₁| ≤ (H:ℝ)^(-399998/10000:ℝ) := by
  filter_upwards [divs,ready hm₂,MX50.log_le,small B] with H hs hu hlog hsm
  intro X hx hX W hw hw' D m₁
  have hh := hsm.big
  have hp : (0:ℝ)<H := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨_,_,_,he,hq⟩ := hlog
  have ht : 0 ≤ T H := by unfold T; positivity
  have hT : T H * (T H * (H:ℝ)^(-40:ℝ)) = (H:ℝ)^(-399998/10000:ℝ) := by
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
  exact outer_difference f hi hs hu hx hX hw hw' (moduli_gt H X B) D m₁ t


end MX52
