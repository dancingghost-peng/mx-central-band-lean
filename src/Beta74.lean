import Scale74
import Phi74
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

def eps (M N d r : ℕ) :=
  √(1/(r:ℝ)) + √(d/(N:ℝ)) + √(√(d/(M:ℝ)))
def size (M N d r : ℕ) := base M N d * height d r * eps M N d r

theorem eps0 (M N d r : ℕ) : 0 ≤ eps M N d r := by unfold eps; positivity
theorem size0 (hd : 0 < d) (hr : 0 < r) (M N : ℕ) : 0 ≤ size M N d r := by
  have hp := zero_lt_one.trans_le (hlo hd hr)
  unfold size base eps;positivity

theorem sq_lb (M N d r : ℕ) :
    1/(r:ℝ) ≤ eps M N d r ^ 2 ∧ d/(N:ℝ) ≤ eps M N d r ^ 2 := by
  constructor
  · have h : √(1/(r:ℝ)) ≤ eps M N d r :=
        le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_iff.mp h).2
  · have h : √(d/(N:ℝ)) ≤ eps M N d r :=
      le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_iff.mp h).2

theorem fourth (M N d r : ℕ) : d/(M:ℝ) ≤ eps M N d r ^ 4 := by
  have h : √(√(d/(M:ℝ))) ≤ eps M N d r :=
    le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact (Real.sqrt_le_iff.mp (Real.sqrt_le_iff.mp h).2).2

def small (d r : ℕ) := (d.divisors.card:ℝ)*r^12 ≤ √d

theorem high_eps (hd : 0 < d) (hr : 0 < r) (hs : small d r) (M N : ℕ) :
    (d.divisors.card:ℝ)*r^10/√d ≤ eps M N d r ^ 4 := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (sq_lb M N d r).1 2)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul, mul_assoc,←pow_add]
  exact hs

theorem root_energy (hd : 0 < d) (hm : d ≤ M) (hn : d ≤ N) (hr : 0 < r)
    (hs : small d r) :
    √(6*N^2/(d:ℝ) * upper M N d r) ≤ 20000*size M N d r ^ 2 := by
  have hp := hlo hd hr
  have hl := zero_lt_one.trans_le hp
  have ha : height d r ≤ height d r ^ 4 := le_self_pow₀ hp (by decide)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(divide_cost hd hr hn M).trans ?_⟩
  rw [pay_zero hd hr (hd.trans_le hm),pay_high hd hr]
  have he := fourth M N d r
  have hf := high_eps hd hr hs M N
  apply (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 18432 * base M N d ^ 4))
      ha hl.le (by positivity))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 382205952 * base M N d ^ 4))
      (by positivity : 0 ≤ height d r ^ 4))).trans
  unfold size
  have hz : 0 ≤ base M N d ^ 4 * height d r ^ 4 * eps M N d r ^ 4 := by positivity
  linarith only [hz]

end MX74
