import Equation26
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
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
def gc (n : ℕ) : ℝ := 2^n*(n.factorial:ℝ)*Real.exp 1
theorem heat (n : ℕ) (x : ℝ) :
    (1+|x|)^n * Real.exp (-(x^2)) ≤ gc n * Real.exp (-(1/2)*x^2) := by
  let w := 1+x^2/2
  have hw : 0 ≤ w := by unfold w; positivity
  have he : 1+|x| ≤ 2*w := by unfold w;nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have hf := (div_le_iff₀ (show 0 < (n.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp w hw n)
  calc
    _ ≤ (2*w)^n * Real.exp (-(x^2)) := by gcongr
    _ ≤ 2^n * (Real.exp w * n.factorial) * Real.exp (-(x^2)) := by rw [mul_pow]; gcongr
    _ = _ := by
      rw [show w = 1+ x^2/2 from rfl,Real.exp_add,
        show -(x^2) = -x^2/2 + -(1/2)*x^2 by ring,Real.exp_add,
        show -(x^2)/2 = -(x^2/2) by ring,Real.exp_neg]
      unfold gc
      field_simp

theorem factor_real {j : ℕ} (hj : j ∈ range 41) (x : ℝ) :
    x^2+((j:ℝ)+1/2)^2 ≤ (42*(1+|x|))^2 := by
  have h : (j:ℝ) ≤ 40 := by exact_mod_cast (show j ≤ 40 from Nat.le_of_lt_succ (mem_range.mp hj))
  nlinarith [sq_abs x,abs_nonneg x,sq_nonneg x]

theorem gaussian27 : Integrable (gauss 1) := by
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    ((42:ℝ)^82*gc 83/(2*π^2))
  apply hi.mono' (show Continuous (gauss 1) by unfold gauss testT;fun_prop).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (gauss_nn _ _)]
  have hh : (∏ j ∈ range 41, (t^2+((j:ℝ)+1/2)^2)) ≤ (42*(1+|t|))^82 := by
    apply le_trans (prod_le_prod (fun i _ => by positivity) (fun j hj => factor_real hj t))
    rw [prod_const,card_range,← pow_mul]
  unfold gauss testT
  rw [div_one]
  apply (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    (show |t| ≤ 1+|t| by linarith) (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ 2*π^2)).trans
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_left (heat 83 t) (show 0 ≤ (42:ℝ)^82/(2*π^2) by positivity)
  convert h using 1 <;> ring

end Spec

end Estimate
end MX19
