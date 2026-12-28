import Grid29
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

theorem logcap_diff (u v : ℝ) : Real.log (cap u)-Real.log (cap v) ≤ |u-v| := by
  have hv := cap_pos v
  rw [← Real.log_div (cap_pos _).ne' hv.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (cap_pos _) hv)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hv,add_mul,one_mul]
  have h : |u-v| ≤ |u-v| * cap v :=
    le_mul_of_one_le_right (abs_nonneg _) (cap_one v)
  have e : |u| ≤ |u-v|+|v| := by simpa using abs_add_le (u-v) v
  unfold cap at *
  linarith

theorem level_diff {x : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) (31/2)) (u v : ℝ) :
    |level29 x u - level29 x v| ≤ 17*|u-v| := by
  have a : |Real.log (cap u)-Real.log (cap v)| ≤ |u-v| := by
    rw [abs_le]
    exact ⟨by linarith [logcap_diff v u,abs_sub_comm v u],logcap_diff u v⟩
  have b : |expo u-expo v| ≤ 2*|u-v| := by
    rw [show expo u-expo v = (π/2)*(|u|-|v|) by unfold expo;ring,
      abs_mul,abs_of_pos (by positivity : 0 < π/2)]
    exact mul_le_mul (by linarith [Real.pi_le_four]) (abs_abs_sub_abs_le_abs_sub u v)
      (abs_nonneg _) (by norm_num)
  rw [show level29 x u - level29 x v =
    (x-1/2)*(Real.log (cap u)-Real.log (cap v))-(expo u-expo v) by unfold level29;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by linarith [hx.1] : 0 ≤ x-1/2)]
  exact (add_le_add (mul_le_mul (show x-1/2 ≤ 15 by linarith [hx.2])
    a (abs_nonneg _) (by norm_num)) b).trans (le_of_eq (by ring))

def twist29 (n : ℕ) (d t : ℝ) (z : ℂ) :=
  17*(z-((n:ℂ)+1+t*Complex.I))^2 -
    d*((z-1/2)*(Real.log (cap t):ℂ)-(expo t:ℂ))

theorem twist_re (n : ℕ) (d t : ℝ) (z : ℂ) :
    (twist29 n d t z).re = 17*((z.re-(n+1))^2 - (z.im-t)^2) - d*level29 z.re t := by
  simp [twist29,pow_two,level29,Complex.mul_re,Complex.mul_im]

end Spec

end Estimate
end MX19
