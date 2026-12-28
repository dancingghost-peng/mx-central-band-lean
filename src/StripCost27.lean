import Type27
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
open Set

def cap (x : ℝ) := 1+|x|
theorem cap_one (x : ℝ) : 1 ≤ cap x := le_add_of_nonneg_right (abs_nonneg _)
theorem cap_pos (x : ℝ) : 0 < cap x := zero_lt_one.trans_le (cap_one _)

theorem peetre (v w : ℝ) :
    cap (v+w/2) ≤ (2*cap v)*cap w ∧ cap w ≤ (2*cap v)*cap (v-w/2) := by
  have l : |v+w/2| ≤ |v| + |w|/2 := by simpa [abs_div] using abs_add_le v (w/2)
  have r : |w|/2 ≤ |v| + |v-w/2| := by
    rw [abs_sub_comm v (w/2)];simpa [abs_div] using (abs_sub_le v 0 (v-w/2))
  unfold cap
  constructor
  · nlinarith [abs_nonneg v,abs_nonneg w,mul_nonneg (abs_nonneg v) (abs_nonneg w)]
  · nlinarith [abs_nonneg v,abs_nonneg (v-w/2),mul_nonneg (abs_nonneg v) (abs_nonneg (v-w/2))]

theorem strip_powers {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hle : b+e ≤ 20)
    (v w : ℝ) :
    cap (v+w/2)^b * cap (v-w/2)^(-e) ≤
      (2*cap v)^20 * cap w^(b-e) := by
  have x := cap_pos v
  have y := cap_pos w
  have z := cap_pos (v-w/2)
  have h := Real.rpow_le_rpow (cap_pos _).le (peetre v w).1 hb
  have l := Real.rpow_le_rpow y.le (peetre v w).2 he
  rw [Real.mul_rpow (by positivity) y.le] at h
  rw [Real.mul_rpow (by positivity) z.le] at l
  have h2 : cap (v-w/2)^(-e) ≤ (2*cap v)^e * cap w^(-e) := by
    rw [Real.rpow_neg z.le,Real.rpow_neg y.le,← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact l
  apply (mul_le_mul h h2 (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : 0 < 2*cap v),← Real.rpow_add y,← sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*cap v by have := cap_one v;linarith) hle).trans
    (by norm_cast)

def expo (x : ℝ) := π*|x|/2
theorem strip_exps (v w : ℝ) :
    Real.exp (-expo (v+w/2))*Real.exp (expo (v-w/2))*Real.exp (-(π*|v|)) ≤ 1 := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  have h : |v-w/2| ≤ 2*|v| + |v+w/2| := by
    have a := abs_sub_le (2*v) 0 (v+w/2)
    simp only [sub_zero,zero_sub,abs_neg] at a
    rw [show 2*v-(v+w/2)=v-w/2 by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
    exact a
  unfold expo
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

end Spec

end Estimate
end MX19
