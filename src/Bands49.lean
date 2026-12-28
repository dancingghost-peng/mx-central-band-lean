import Sheets49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

open Real
def low : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
theorem low_eq (t : ℝ) (ht : 0 < t) (h : t ≤ 1) : low t = 1 := by
  apply low.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact h
theorem high_eq (t : ℝ) (ht : 2 ≤ t) : low t = 0 := by
  apply low.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
  exact ht
def dualBand : Test where
  f t := (exp t:ℂ)*((low (exp t):ℂ) - (low (2*exp t):ℂ))
  sm := (Complex.ofRealCLM.contDiff.comp contDiff_exp).mul ((Complex.ofRealCLM.contDiff.comp (low.contDiff.comp contDiff_exp)).sub
    (Complex.ofRealCLM.contDiff.comp (low.contDiff.comp (contDiff_const.mul contDiff_exp))))
  cp := by
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨Set.Icc (log (1/2)) (log 2),isCompact_Icc,?_⟩
    intro t ht
    simp only [Set.mem_Icc,not_and] at ht
    by_cases h : log (1/2) ≤ t
    · have hh := exp_lt_exp.mpr (lt_of_not_ge (ht h))
      rw [exp_log (by norm_num)] at hh
      rw [high_eq _ hh.le,high_eq _ (by linarith),sub_self,mul_zero]
    · have hh := exp_lt_exp.mpr (lt_of_not_ge h)
      rw [exp_log (by norm_num)] at hh
      rw [low_eq _ (exp_pos _) (by linarith),low_eq _ (by positivity) (by linarith),sub_self,mul_zero]
def bands49 : Bands23 where
  low := low
  band := dualBand
  small := low_eq
  big := high_eq
  range := fun _ _ => ⟨low.nonneg,low.le_one⟩
  read := by
    intro x hx
    simp only [Test.read,if_pos hx,dualBand,exp_log hx,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),one_mul]
end MX49
