import Shift27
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

def shifted4 (u : ℝ) : ℂ := u-4*Complex.I
def negQ (T u : ℝ) : ℂ :=
  Complex.I / π * (↑(2*π:ℝ):ℂ)^8 / Real.sqrt π *
  (Complex.Gamma ((17:ℂ)/2+orderP u))⁻¹ * (Real.cosh (π*u):ℂ)⁻¹ *
  (hk T (shifted4 u)*shifted4 u)
def negA (x u : ℝ) : ℂ :=
  (↑(2*π*Real.exp (x/2):ℝ):ℂ)^orderP u *
    ∫ a in Set.Ioo (0:ℝ) π, (Real.cos (4*π*Real.exp (x/2)*Real.cos a):ℂ)*
      (Real.sin a:ℂ)^16*angleP u a
theorem negA_le (x u : ℝ) : ‖negA x u‖ ≤ π := by
  rw [negA,norm_mul,norm_power (by positivity) (by simp [orderP]),one_mul]
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioo 0 π) := integrableOn_const (by simp)
  apply le_trans _ (show (∫ a in Set.Ioo (0:ℝ) π, (1:ℝ)) ≤ π by
    simp [Real.volume_real_Ioo,Real.pi_pos.le])
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  rw [norm_mul,norm_mul,angleP_norm _ _ ha.1 ha.2,mul_one,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_one₀ (Real.abs_cos_le_one _) (by positivity)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))

def Shift4 (T : ℝ) := ∀ x : ℝ, logKernel T x =
  (Real.exp (4*x):ℂ) * ∫ u, negQ T u * negA x u
theorem left_damp {T : ℝ} (h : Shift4 T) (g : Integrable (negQ T)) (x : ℝ) :
    ‖damp (logKernel T) x‖ ≤ Real.exp (1/2*x) * ((∫ u, ‖negQ T u‖)*π) := by
  rw [damp,h,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
    show -(7/2)*x+4*x = 1/2*x by ring,norm_mul,Complex.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (g.norm.mul_const _)
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (negA_le x _) (norm_nonneg _)

theorem damp_int {T : ℝ} (ht : 1 ≤ T) (jp : PoissonJ)
    (sm : ContDiff ℝ ∞ (logKernel T)) (h : Shift4 T) (g : Integrable (negQ T)) :
    Integrable (damp (logKernel T)) := by
  have hc : Continuous (damp (logKernel T)) := by
    have := sm.continuous;unfold damp;fun_prop
  have hb := kernel_uniform jp.bound (by norm_num) (gaussian_power ht gaussian27).1
  rw [← integrableOn_univ,← (Set.Iic_union_Ioi : Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ), integrableOn_union]
  constructor
  · apply ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/2) 0).mul_const
      ((∫ u, ‖negQ T u‖)*π)).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall (left_damp h g)
  · apply ((integrableOn_exp_mul_Ioi (by norm_num : -(7/2:ℝ)<0) 0).mul_const
      (π*(2*2)*(∫ u, gauss T u))).mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [damp,norm_mul,Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

end Spec

end Estimate
end MX19
