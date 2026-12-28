import Phase28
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

open scoped Interval
theorem ang_measR (w t : ℝ) :
    AEStronglyMeasurable (angular w t) (volume.restrict (Set.Ioo 0 π)) := by
  have e : angular w t = angF w t := by
    funext x;simp [angF,angular,angZ,angleP,orderP]
  rw [e];exact ang_meas _ _

theorem angle_int {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) (w t : ℝ) :
    IntervalIntegrable (angular w t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine IntegrableOn.mono_set ?_ (Set.Ioo_subset_Ioo ha hb)
  exact (show IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioo 0 π) volume from
    integrableOn_const (by simp)).mono' (ang_measR _ _) ((ae_restrict_mem measurableSet_Ioo).mono
      (ang_norm w t))

theorem angle_triv {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) (w t : ℝ) :
    ‖∫ x in a..b, angular w t x‖ ≤ b-a := by
  rw [intervalIntegral.integral_of_le hab,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply (norm_setIntegral_le_of_norm_le_const (C:=1) (by simp)
    (fun x hx => ang_norm w t x (Set.Ioo_subset_Ioo ha hb hx))).trans
  simp [Real.volume_real_Ioo,hab]

theorem middle_est {w d : ℝ} (hw : 0 < w) (hd : 0 < d) (h : d ≤ 1) (t : ℝ) :
    w*‖∫ x in d..(π-d), angular w t x‖ ≤ 20*(1+4*|t|)/d^2 := by
  have hd' : d ≤ π-d := by linarith [Real.two_le_pi]
  have hp {x : ℝ} (hx : x ∈ Set.Icc d (π-d)) : 0 < Real.sin x :=
    (half_pos hd).trans_le (sine_lower hd hx)
  have hc : ContinuousOn (residueA w t) (Set.Icc d (π-d)) := by
    have hh : ContinuousOn (angleP t) (Set.Icc d (π-d)) :=
      fun x hx => (d_angular t x (hp hx)).continuousAt.continuousWithinAt
    unfold residueA
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hp hx).ne')
  have hi : IntervalIntegrable (residueA w t) volume d (π-d) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd').mpr hc.integrableOn_Icc
  have hj := (angle_int hd.le (show π-d ≤ π by linarith) hd' w t).const_mul (w:ℂ)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitiveA w t)
    (fun x hx => prim_deriv w t x (hp (by rwa [Set.uIcc_of_le hd'] at hx))) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul] at he
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=d) (b:=π-d)
    (f:=residueA w t) (C:=(1+4*|t|)*4/d^2)
    fun x hx => (prim_est w t hd (by rw [Set.uIoc_of_le hd'] at hx;exact Set.Ioc_subset_Icc_self hx)).2
  have p := (prim_est w t hd (show d ∈ Set.Icc d (π-d) from ⟨le_rfl,hd'⟩)).1
  have q := (prim_est w t hd (show π-d ∈ Set.Icc d (π-d) from ⟨hd',le_rfl⟩)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hd')] at b
  nth_rw 1 [← Complex.norm_of_nonneg hw.le]
  rw [← norm_mul,
    show (w:ℂ)*(∫ x in d..(π-d),angular w t x) =
      (∫ x in d..(π-d),residueA w t x) - (primitiveA w t (π-d)-primitiveA w t d)
      by linear_combination -he]
  apply (norm_sub_le ..).trans
  apply (add_le_add b ((norm_sub_le ..).trans (add_le_add q p))).trans
  apply le_trans (b:=(1+4*|t|)*4/d^2*4+(2/d+2/d))
  · gcongr;linarith [Real.pi_le_four]
  field_simp
  linarith [abs_nonneg t]

end Spec

end Estimate
end MX19
