import Amount50
import Max50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


theorem price_diff (diag : Bool) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W : ℕ, ∀ hw : 0 < W, (W:ℝ) ≤ T H →
      ∀ D m₁ m₂, |totalPrice H hw X (moduli_gt H X B) D m₁ m₂ -
        priceR diag H hw X (moduli_gt H X B) D m₁ m₂| ≤ (H:ℝ)^(9972/10000:ℝ) := by
  filter_upwards [divs,MX50.log_le,small B] with H hs hlog hsm
  intro X hx hX W hw hw' D m₁ m₂
  have hh := hsm.big
  have hp : (0:ℝ)<H := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨_,_,_,he,hq⟩ := hlog
  have ht : 0 ≤ T H := by unfold T; positivity
  have hT : T H * (T H * (H:ℝ)^(997/1000:ℝ)) = (H:ℝ)^(9972/10000:ℝ) := by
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
  exact difference diag f hs hx hX hw hw' (moduli_gt H X B) D m₁ m₂ t

end MX50
