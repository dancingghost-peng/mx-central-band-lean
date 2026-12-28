import Rule55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

/-- T uses the shorter of the two possible prefixes. -/
theorem t_margins {a j : ℝ} (h : routeT a j) (hj : 13/100 ≤ j) :
    let m := min a (1-a+j)
    536/1000 < m ∧ 2*m-1 ≤ j ∧ j < 24/100 ∧
    m+3*j < 128/100 ∧ m < 6115/10000 ∧
    m - 1/2 - j ≤ -65/1000 ∧
    7/64 + 3*j/2 + (m-1/2)/2 - 1/2 < -1/1600 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  dsimp only
  rcases le_total a (1-a+j) with e|e
  · rw [min_eq_left e]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rw [min_eq_right e]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The two exponents in the squared estimate (30), with 3 nu already paid. -/
theorem w_margins {a j : ℝ} (h : routeW a j) (hj : 13/100 ≤ j) :
    536/1000 < a ∧ a < 574/1000 ∧ a-1/2 < j ∧
    2*a-1-j+3/100000 < -17/100000 ∧
    5*a/2+j/2-3/2+3/100000 < -47/100000 := by
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem b_margins {a : ℝ} (h : routeB a) :
    1/2 ≤ max a (1-a) ∧ max a (1-a)+1/2000 < 538/1000 := by
  obtain ⟨ha,hb⟩ := h
  rw [max_def];split <;> constructor <;> linarith

end MX55
