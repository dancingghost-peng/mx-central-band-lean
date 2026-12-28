import Row54
import Split54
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

def mass (H i : ℕ) := 5*((N H i).n:ℝ)*B
def cross (H i d : ℕ) := mass H i*(mass H i*onePair H i d)
theorem cross_cost (c : Context H i d X) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, linear (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤ cross H i d := by
  obtain ⟨f⟩ := c.geom
  let C := cell H i hw X κ
  let A := C.image inn
  have hc : (A.card:ℝ) ≤ mass H i := pair_count f
  have he : 0 ≤ onePair H i d := by unfold onePair T;positivity
  have hp : 0 ≤ mass H i := by unfold mass B;positivity
  have hs (q : ℕ) (hq : q ∈ block (Qs d).n) :=
    linear_pair (Qs d) (M H i) C X h (Nat.zero_lt_one.trans (digits f hq).1)
  change ‖∑ q ∈ block (Qs d).n, linear (Qs d) (M H i) C X h q‖ ≤ _
  rw [sum_congr rfl hs,sum_comm]
  apply (norm_sum_le _ _).trans
  unfold cross
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg hp he))
  rw [←nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc he)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun y hy => one_row c hx hy hh

end MX54
