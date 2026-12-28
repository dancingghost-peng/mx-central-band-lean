import KInt30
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

def pairK (ν b : ℂ) (x r : ℝ) := lk ν 1 x * lk b x⁻¹ r
theorem kp_int {ν b : ℂ} (hb : 0 < b.re) (ha : 0 < (ν+b).re) :
    Integrable (Function.uncurry (pairK ν b))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  have hm : Measurable (Function.uncurry (pairK ν b)) := by
    unfold Function.uncurry pairK lk lx pl;fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (lk_integral hb (inv_pos.mpr hx)).const_mul (lk ν 1 x)
  · apply ((lk_integral ha zero_lt_one).norm.mul_const (Real.Gamma b.re)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0 < x := hx
    simp only [Function.uncurry,pairK,norm_mul]
    rw [integral_const_mul,lk_mass hb (inv_pos.mpr hp),one_div,inv_inv,lk_norm _ _ hp,
      lk_norm _ _ hp,Complex.add_re,show ν.re+b.re-1 = ν.re-1+b.re by ring,Real.rpow_add hp]
    ring

theorem kp_eval {ν b : ℂ} (hb : 0 < b.re) (ha : 0 < (ν+b).re) :
    IntegrableOn (fun r => intK ν r * pl r (b-1)) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), intK ν r * pl r (b-1)) = Complex.Gamma (ν+b)*Complex.Gamma b := by
  have h := kp_int hb ha
  have e (r : ℝ) : intK ν r * pl r (b-1) = ∫ x in Set.Ioi (0:ℝ), pairK ν b x r := by
    rw [intK,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold sch pairK lk lx
    rw [mul_comm (r:ℂ) (↑(x⁻¹):ℂ)]
    ring
  simp_rw [e]
  refine ⟨h.integral_prod_right,?_⟩
  rw [← integral_integral_swap h]
  have he := lk_value ha zero_lt_one
  rw [show pl 1 (-(ν+b)) = 1 by simp [pl],one_mul] at he
  rw [← he,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hx
  unfold pairK
  have q : pl x⁻¹ (-b) = pl x b := by simp [pl,Real.log_inv]
  rw [integral_const_mul,lk_value hb (inv_pos.mpr hp),q,lk,lk,
    show ν+b-1 = ν-1+b by ring,← pl_mul]
  ring

end Spec

end Estimate
end MX19
