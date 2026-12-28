import Bundle74
import Corr74
import Gram74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {e e' : ℕ × ℕ} {z : ℕ → ℕ → ℂ}
theorem product_bound (hd : 0 < d) (hm : d ≤ M) (a : Range d r P)
    (he : e ∈ edges P) (he' : e' ∈ edges P) (hz : ∀ p q, ‖z p q‖ ≤ 1) (N X : ℕ) :
    ‖∑ u ∈ cells (2*N) d, packet M d X z e u * conj (packet M d X z e' u)‖ ≤
    scale M d r ^ 2 * total M N d X e e' := by
  apply (gram_weight (cells (2*N) d) (primitive d (prod e)) (primitive d (prod e'))
    (wave d X e) (wave d X e') (wt M d z e) (wt M d z e')).trans
  simp only [total,mul_sum]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro k _
  have hb : 0 ≤ scale M d r * rate M (d*prod e) h := by unfold scale rate;positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (wt_bound hd hm a he hz h)
    (wt_bound hd hm a he' hz k) (norm_nonneg _) hb) (norm_nonneg (corr N d X e e' h k))).trans
  exact le_of_eq (by ring)

theorem split_bound (hd : 0 < d) (hm : d ≤ M) (a : Range d r P)
    (hz : ∀ p q, ‖z p q‖ ≤ 1) (N X : ℕ) :
    energy M N X d P z ≤
      scale M d r ^ 2 * ∑ e ∈ edges P, ∑ e' ∈ edges P, total M N d X e e' := by
  simp only [MX73.Shift.energy,bundle_eq a,mul_sum]
  apply (gram_norm (cells (2*N) d) (edges P) (packet M d X z)).trans
  exact sum_le_sum fun _ he => sum_le_sum fun _ he' => product_bound hd hm a he he' hz N X

theorem Zpos (hd : 0 < d) (hr : 0 < r) (M N : ℕ) : 0 ≤ Z M N d (lim r) := by
  have hl : 0 < lim r := by unfold lim;positivity
  have := log_nonneg (by exact_mod_cast Nat.mul_pos hd hl : 1 ≤ (d:ℝ)*lim r)
  unfold Z;positivity

theorem Ypos (N d T : ℕ) : 0 ≤ Y N d T := mul_nonneg (factor_pos ..) (by positivity)

theorem row_bound (W : Weil42) (hd : 0 < d) (hm : d ≤ M) (hn : d ≤ N)
    (hx : X.Coprime d) (a : Range d r P) (he : e ∈ edges P) :
    (∑ e' ∈ edges P, total M N d X e e') ≤
      2*Z M N d (lim r) + lim r * Y N d (lim r) := by
  apply (sum_le_sum fun e' he' => total_bound W hd hm hn hx a he he').trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast twice a he)
    (Zpos hd a.pos M N)) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count a)) (Ypos ..))

def upper (M N d r : ℕ) : ℝ :=
  scale M d r ^ 2 * (lim r * (2*Z M N d (lim r) + lim r * Y N d (lim r)))

theorem energy74 (W : Weil42) (hd : 0 < d) (hm : d ≤ M) (hn : d ≤ N)
    (hx : X.Coprime d) (a : Range d r P) (hz : ∀ p q, ‖z p q‖ ≤ 1) :
    energy M N X d P z ≤ upper M N d r := by
  apply (split_bound hd hm a hz N X).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (sum_le_sum fun _ h => row_bound W hd hm hn hx a h).trans
  rw [sum_const,nsmul_eq_mul]
  have := Zpos hd a.pos M N
  have hy := Ypos N d (lim r)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count a)) (by positivity)

end MX74
