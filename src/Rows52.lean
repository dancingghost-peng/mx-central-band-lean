import Tags52
import Residual52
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

variable {m : ℕ}
def each (H i d : ℕ) : ℝ := MX50.factor H i d * ((2*(firstCut H i d:ℝ))^2 *
    (5*(K H i).n*loss H))
theorem nonneg (H i d : ℕ) : 0 ≤ each H i d := by
  unfold each MX50.factor loss
  positivity

theorem on_row (f : Frame H i d) (hi : i ∈ indices H) (hu : Ready H m)
    (hx : H ≤ X) (hX : X < 2*H) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    (D j v : ℕ) (b : ℝ) :
    |MX51.regularOnly H i X d D m b r j v - specOnly H i X d D b r j v| ≤ each H i d := by
  unfold MX51.regularOnly specOnly
  dsimp only
  by_cases hp : Pair H i X (radius H i d D) (firstCut H i d) j v r
  · rw [dif_pos hp,if_pos hp,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold each
    rw [←MX52.partition (firstCut H i d) j v,sum_mul,mul_sum]
    apply sum_le_sum
    intro e he
    rw [dif_pos he,←mul_sub,add_sub_cancel_right,abs_mul,abs_of_nonneg (fpos ..)]
    exact mul_le_mul_of_nonneg_left (on_tag f hi hu ⟨hp,he⟩ hx hX hr) (fpos ..)
  rw [dif_neg hp,if_neg hp,sub_zero,abs_zero]
  exact nonneg ..
end MX52
