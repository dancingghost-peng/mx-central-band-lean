import Scale28
import Sum28
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 650000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

theorem one_abs {T : ℝ} (ht : 1 ≤ T) (u : ℝ) {s : ℂ} (a : 0 < s.re) (b : s.re < 1/3) :
    IntegrableOn (densityM (fun y => piece T y u) s) (Set.Ioi 0) := by
  obtain ⟨C,_,h⟩ := piece_cost ht
  have hm : Measurable (fun y => piece T y u) := by
    have z := (piece_meas T).comp (show Measurable (fun y : ℝ => (y,u)) by fun_prop)
    exact z
  have he : Measurable (densityM (fun y => piece T y u) s) := by
    have h₁ : Measurable (fun y : ℝ => Complex.exp (s*(Real.log y:ℂ))) := by fun_prop
    have h₂ : Measurable (fun y : ℝ => (y:ℂ)) := by fun_prop
    have z := (hm.mul h₁).div h₂
    exact z
  apply ((cost_int a b).mul_const (C*fading u)).mono' he.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h0 : 0 < y := hy
  rw [densityM,norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,Complex.norm_of_nonneg h0.le,yCost,Real.rpow_sub_one h0.ne',
    Real.rpow_def_of_pos h0]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h y h0 u)
    (by positivity)) h0.le).trans
  rw [mul_comm s.re (Real.log y)]
  exact le_of_eq (by ring)

theorem one_mell {T : ℝ} (ht : 1 ≤ T) (u : ℝ) {s : ℂ} (a : 0 < s.re) (b : s.re < 1/3) :
    momentM (fun y => piece T y u) s = rawM T s u := by
  have hν : (orderP u).re = 0 := by simp [orderP]
  have ha : 0 < (jA s u).re := by simp [jA];linarith
  have hb : 0 < (jB s u).re := by simp [jB];linarith
  have hab : jA s u + jB s u = 1+orderP u := by unfold jA jB orderP;ring
  have hf : Measurable (fun x => jWeight T u * jScaled (orderP u) x) :=
    measurable_const.mul (jScaled_meas _)
  obtain ⟨hi,eq⟩ := sq_change (f:=fun x => jWeight T u * jScaled (orderP u) x * pl x (-jB s u))
    ((one_abs ht u a b).const_mul (2*pl (2*π) s)) (j_dy T u s)
  rw [integral_const_mul,lap_dual hf ha hb hab hi (lap_bessel hν (jWeight T u))] at eq
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α:=ℂ)) (pl_ne (2*π) s))
  rw [momentM,← eq,rawM,facM,outer,powerPi,← pl_pow (by positivity),pl_neg]
  have hn := pl_ne (2*π) s
  unfold jWeight jA jB
  field_simp

end Spec

end Estimate
end MX19
