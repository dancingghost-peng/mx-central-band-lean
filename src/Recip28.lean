import Lap28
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

open scoped Topology
theorem lk_back {a : ℂ} (ha : 0 < a.re) :
    (∫ b in Set.Ioi (0:ℝ), pl b (-1-a)*lx 1 b⁻¹) = Complex.Gamma a := by
  have h := lk_value ha zero_lt_one
  rw [show pl 1 (-a) = 1 by simp [pl],one_mul] at h
  rw [← h,← integral_comp_rpow_Ioi (lk a 1) (show (-1:ℝ) ≠ 0 by norm_num)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  have hp : 0 < b := hb
  have he : pl b⁻¹ (a-1) = pl b (1-a) := by
    rw [pl,pl,Real.log_inv,Complex.ofReal_neg]
    congr 1;ring
  rw [abs_neg,abs_one,one_mul,Real.rpow_neg_one,lk,he,Complex.real_smul,
    Complex.ofReal_cpow hp.le,← pl_pow hp,← mul_assoc,pl_mul]
  push_cast;congr 2;ring

theorem lk_joint {f : ℝ → ℂ} (hf : Measurable f) {B : ℂ} (hb : 0 < B.re)
    (hi : IntegrableOn (fun x => f x * pl x (-B)) (Set.Ioi 0)) :
    Integrable (Function.uncurry (fun x b => f x * lk B x b))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  have hm : Measurable (Function.uncurry (fun x b => f x * lk B x b)) :=
    (hf.comp measurable_fst).mul (lk_meas B)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (lk_integral hb hx).const_mul (f x)
  · apply (hi.norm.mul_const (Real.Gamma B.re)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Function.uncurry,norm_mul]
    rw [integral_const_mul,lk_mass hb hx,pl_norm hx,Complex.neg_re,Real.rpow_neg (le_of_lt hx),
      one_div,Real.inv_rpow (le_of_lt hx),mul_assoc]

theorem lap_dual {f : ℝ → ℂ} (hf : Measurable f) {A B ν α : ℂ}
    (ha : 0 < A.re) (hb : 0 < B.re) (hab : A+B = 1+ν)
    (hi : IntegrableOn (fun x => f x * pl x (-B)) (Set.Ioi 0))
    (h : ∀ b : ℝ, 0 < b → (∫ x in Set.Ioi (0:ℝ), f x * lx b x) =
      α * pl b (-1-ν) * lx 1 b⁻¹) :
    (∫ x in Set.Ioi (0:ℝ), f x * pl x (-B)) = α * Complex.Gamma A / Complex.Gamma B := by
  apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos hb)).mpr
  rw [← integral_mul_const,← lk_back ha,← integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap (lk_joint hf hb hi)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [integral_const_mul,lk_value hb hx,mul_assoc]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hx
    have e (x : ℝ) : f x * lk B x b = pl b (B-1) * (f x * lx b x) := by
      rw [lk,lx,lx,mul_comm (x:ℂ)];ring
    simp_rw [e]
    rw [integral_const_mul,h b hx,show -1-A = (B-1)+(-1-ν) by linear_combination -hab,
      ← pl_mul];ring
end Spec

end Estimate
end MX19
