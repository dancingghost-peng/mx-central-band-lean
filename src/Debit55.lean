import Low55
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

def first4 (s : Support H) (X t : ℕ) (Q : Finset ℕ) :=
  ∑ i ∈ range 4, cost s X t Q i
def last7 (s : Support H) (X t : ℕ) (Q : Finset ℕ) :=
  ∑ j ∈ range 7, cost s X t Q (4+j)
theorem debit_eq (s : Support H) (X t : ℕ) (Q : Finset ℕ) :
    debit s X t Q = first4 s X t Q + last7 s X t Q :=
  sum_range_add (cost s X t Q) 4 7

theorem last_nonneg (s : Support H) (X t : ℕ) (Q : Finset ℕ) : 0 ≤ last7 s X t Q := by
  unfold last7 cost
  positivity

theorem power_le (a : Room H) : (H:ℝ)^(14/25:ℝ) ≤ size H 8 := by
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := a.big;omega)
  rw [size,le_div_iff₀ (pow_pos a.pos _)]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL (by decide : 8 ≤ 400)).trans a.drift)
    (by positivity : 0 ≤ (H:ℝ)^(14/25:ℝ))).trans
  rw [MX50.T,←rpow_add (by linarith : 0 < (H:ℝ))]
  exact (rpow_le_rpow_of_exponent_le hp (by norm_num :
    (14:ℝ)/25+1/10000 ≤ 1)).trans (rpow_one _).le

theorem first_four :
    ∀ᶠ H : ℕ in atTop, ∀ X t, H ≤ X → X < 2*H → t ≤ H/2 →
    ∀ s : Support H, ∀ Q ⊆ Icc 1 H, first4 s X t Q ≤ 168*size H 8 := by
  filter_upwards [room53,first_three] with H a h
  intro X t hx hX ht s Q hq
  have hs := (h X t hx hX ht s Q hq).trans
    (mul_le_mul_of_nonneg_left (power_le a) (by norm_num))
  have h₃ := low_cost a hx hX ht s hq
  rw [first4,show 4=3+1 by rfl,Finset.sum_range_succ,show 3=2+1 by rfl,Finset.sum_range_succ,
    show 2=1+1 by rfl,Finset.sum_range_succ,sum_range_one]
  linarith only [hs,h₃]

end MX55
