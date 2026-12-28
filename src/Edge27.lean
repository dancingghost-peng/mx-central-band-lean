import Negative27
import Poisson27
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
def logM (T : ℝ) (s : ℂ) (x : ℝ) := logKernel T x * Complex.exp (s*x/2)
theorem logM_norm (T : ℝ) (s : ℂ) (x : ℝ) :
    ‖logM T s x‖ = ‖logKernel T x‖ * Real.exp (s.re*x/2) := by
  rw [logM,norm_mul,Complex.norm_exp];simp

theorem small_norm {T : ℝ} (h : Shift4 T) (g : Integrable (negQ T)) (x : ℝ) :
    ‖logM T (-15/2) x‖ ≤ Real.exp (1/4*x)*((∫ u, ‖negQ T u‖)*π) := by
  have ht := left_damp h g x
  rw [damp,norm_mul,Complex.norm_of_nonneg (by positivity)] at ht
  have a := mul_le_mul_of_nonneg_left ht (le_of_lt (Real.exp_pos (-(1/4)*x)))
  rw [← mul_assoc,← Real.exp_add,← mul_assoc,← Real.exp_add] at a
  rw [logM_norm,mul_comm]
  norm_num
  rw [show -(1/4)*x + -(7/2)*x = -(15/2*x)/2 by ring,
    show -(1/4)*x+1/2*x = 1/4*x by ring] at a
  exact a

theorem lower_edge {T G : ℝ} (st : Stirling G) (ht : 1 ≤ T)
    (sm : ContDiff ℝ ∞ (logKernel T)) (h : Shift4 T) : Integrable (logM T (-15/2)) := by
  have hc : Continuous (logM T (-15/2)) := by have := sm.continuous; unfold logM;fun_prop
  have hb := kernel_uniform j_bound (by norm_num) (gaussian_power ht gaussian27).1
  rw [← integrableOn_univ,← (Set.Iic_union_Ioi : Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ), integrableOn_union]
  constructor
  · apply ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/4) 0).mul_const
      ((∫ u, ‖negQ T u‖)*π)).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall (small_norm h (neg_int ht st))
  · apply ((integrableOn_exp_mul_Ioi (by norm_num : -(15/4:ℝ)<0) 0).mul_const
      (π*(2*2)*(∫ u, gauss T u))).mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [logM_norm,mul_comm,show (-15/2:ℂ).re*x/2 = -(15/4)*x by norm_num;ring]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

end Spec

end Estimate
end MX19
