import Exponent54
import Tail54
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

variable {Q : Finset ℕ}

theorem corr_bound (c : Context H i d X) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H i hw X κ hq d) (M H i).test X‖ ≤ nearCap H i d/2 := by
  obtain ⟨f⟩ := c.geom
  have hv : (H:ℝ) ≤ nearCap H i d := by
    rw [nearCap,le_div_iff₀ (pow_pos c.ok.pos _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ c.ok.oneL
      (by decide : 390 ≤ 400)).trans (c.ok.drift.trans (lower_rate f))) (by positivity)
  let F := single (Qs d) (M H i) (cell H i hw X κ) X
  have he (h : ℤ) (hh : h ∈ modes54 H i d) :
      ‖F h‖ ≤ billK H i d + 2*cross H i d := by
    unfold F
    rw [single_split]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact add_le_add (constant_cost c hh) (mul_le_mul_of_nonneg_left (cross_cost c hh) (by norm_num))
  apply (norm_le_norm_sub_add _ (∑ h ∈ modes54 H i d, F h)).trans
  apply le_trans (add_le_add (tail c hw κ hq) ((norm_sum_le _ _).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,modes54,Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,small_k f,small_cross f,(high_room c.ok).2.1]

theorem pair_bill (ls : LS) (sw : PrimeSW H) (c : Context H i d X)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    bill53 H i hw X κ hq d ≤ nearCap H i d := by
  obtain ⟨f⟩ := c.geom
  unfold bill53
  dsimp only
  exact (add_le_add (zero_bound ls sw c.ok f c.lo c.hi hw κ hq)
    (corr_bound c hw κ hq)).trans (by linarith)

end MX54
