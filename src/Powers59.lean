import Block59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

def eps : ℝ := 1/100000
def save : ℝ := 1/4000

structure Range59 (f z : ℝ) : Prop where
  top : 7/64+3*z/2+f/2-1/2 ≤ -1/2000
  low : 7/64+(3/2+7/64)*z-1/2 ≤ -1/2000

theorem route59 {a z : ℝ} (ht : MX55.routeT a z) (hz : 13/100 ≤ z) :
    Range59 (min a (1-a+z)-1/2) z := by
  have := (MX55.t_margins ht hz).2.2.2.2.2.2
  constructor <;> linarith [MX55.t_small ht]

theorem exp59 {h f z : ℝ} (hh : 1 ≤ h) (r : Range59 f z) :
    let T := h^eps
    let J := h^z
    let U := h^f
    let M := h^(1+f-z)
    T^11*h^(7/64:ℝ)*J*(U+Real.sqrt U*J^(7/64:ℝ)) ≤
      2*h^(-save)*Real.sqrt M := by
  intro T J U M
  have hp := zero_lt_one.trans_le hh
  have ht : T^11*h^(7/64:ℝ)*J*U ≤ h^(-save)*Real.sqrt M := by
    unfold T J U M
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul_natCast hp.le,
      ←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hh
    unfold eps save
    push_cast
    linarith [r.top]
  have he : T^11*h^(7/64:ℝ)*J*(Real.sqrt U*J^(7/64:ℝ)) ≤ h^(-save)*Real.sqrt M := by
    unfold T J U M
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,
      ←Real.rpow_mul hp.le,←Real.rpow_mul_natCast hp.le]
    simp only [←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hh
    unfold eps save
    push_cast
    linarith [r.low]
  rw [mul_add]
  linarith

theorem U_room {h u f z : ℝ} (hh : 1 ≤ h) (hu : 0 < u) (hU : u ≤ h^eps*h^f) :
    u+Real.sqrt u*(h^z)^(7/64:ℝ) ≤
      h^eps*(h^f+Real.sqrt (h^f)*(h^z)^(7/64:ℝ)) := by
  have hp := zero_lt_one.trans_le hh
  have ht : 1 ≤ h^eps := Real.one_le_rpow hh (by unfold eps;norm_num)
  rw [mul_add,←mul_assoc]
  apply add_le_add hU
  have hv : Real.sqrt u ≤ h^eps*Real.sqrt (h^f) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hu.le,mul_pow,Real.sq_sqrt (by positivity)]
    exact hU.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide : 2 ≠ 0)) (by positivity))
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end MX59
