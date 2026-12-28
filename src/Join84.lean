import Row84
import Tail84
import Small84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {Q : Finset ℕ}
theorem corr_bound (c : Ctx84 H i d X) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H X i.1 i.2 l hw κ hq d) (ms i.1).test X‖ ≤ price H i.1 i.2 d/2 := by
  obtain ⟨f⟩ := c.geom
  have hv : (H:ℝ) ≤ price H i.1 i.2 d := by
    rw [price,cap,le_div_iff₀ (pow_pos c.ok.pos _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ c.ok.oneL
      (by decide : 390 ≤ 400)).trans (f.data.rate)) (by positivity)
  let F := single (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X
  have he (h : ℤ) (hh : h ∈ modes84 H i d) :
      ‖F h‖ ≤ billK84 H i d + 2*cross84 H i d := by
    unfold F
    rw [single_split]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact add_le_add (constant_cost (l:=l) (hw:=hw) (κ:=κ) c hh) (mul_le_mul_of_nonneg_left (cross_cost (l:=l) (hw:=hw) (κ:=κ) c hh) (by norm_num))
  apply (norm_le_norm_sub_add _ (∑ h ∈ modes84 H i d, F h)).trans
  apply le_trans (add_le_add (tail (l:=l) c hw κ hq) ((norm_sum_le _ _).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,modes84,Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,small_k f,small_cross f,(high_room c.ok).2.1]

end MX84

