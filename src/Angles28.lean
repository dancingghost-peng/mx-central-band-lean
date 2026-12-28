import Contour28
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

open Metric
def angF (w z : ℂ) (a : ℝ) :=
  Complex.cos (w*(Real.cos a:ℂ))*angZ (2*Complex.I*z) a
def arcF (w z : ℂ) := ∫ a in Set.Ioo (0:ℝ) π, angF w z a
theorem ang_meas (w z : ℂ) :
    AEStronglyMeasurable (angF w z) (volume.restrict (Set.Ioo 0 π)) := by
  have e : ContinuousOn (angZ (2*Complex.I*z)) (Set.Ioo 0 π) := by
    apply ContinuousOn.cpow (by fun_prop) continuousOn_const
    intro x h
    exact Or.inl (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
  exact ((show Continuous (fun a : ℝ => Complex.cos (w*(Real.cos a:ℂ))) by
    fun_prop).continuousOn.mul e).aestronglyMeasurable measurableSet_Ioo

theorem ang_diff (w z : ℂ) (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) π) :
    DifferentiableAt ℂ (angF w · a) z := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  unfold angF angZ
  simp only [Complex.cpow_def_of_ne_zero hn]
  fun_prop

theorem ang_major {R : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z : ℂ, ‖w‖ ≤ R → z.im ≤ 0 →
      ∀ a ∈ Set.Ioo (0:ℝ) π, ‖angF w z a‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    Complex.continuous_cos.continuousOn
  refine ⟨max 0 C,le_max_left ..,fun w z hw hz a ha => ?_⟩
  have hp := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  rw [angF,norm_mul,angZ,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hp.le
    (Real.sin_le_one _) (by simp;linarith)))
  apply le_trans (h _ _) (le_max_right ..)
  rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans hw

theorem arc_major {R : ℝ} :
    ∃ C : ℝ, ∀ w z : ℂ, ‖w‖ ≤ R → z.im ≤ 0 → ‖arcF w z‖ ≤ C := by
  obtain ⟨C,_,h⟩ := ang_major (R:=R)
  refine ⟨∫ _ in Set.Ioo (0:ℝ) π, C,fun w z hw hz => ?_⟩
  apply norm_integral_le_of_norm_le (integrableOn_const (by simp))
  exact (ae_restrict_mem measurableSet_Ioo).mono (h w z hw hz)

theorem arc_c (w : ℂ) (a : ℝ) : ContinuousOn (arcF w) (down a) := by
  obtain ⟨C,_,h⟩ := ang_major (R:=‖w‖)
  apply continuousOn_of_dominated (F:=angF w) (fun z _ => ang_meas _ _)
    _ (show Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioo 0 π)) from integrableOn_const (by simp))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (show Differentiable ℂ (angF w · x) from fun z => ang_diff w z x hx).continuous.continuousOn
  · intro z hz;exact (ae_restrict_mem measurableSet_Ioo).mono (h w z le_rfl hz.2)

theorem arc_z (w : ℂ) {z : ℂ} (hz : z.im < 0) : DifferentiableAt ℂ (arcF w) z := by
  obtain ⟨C,_,h⟩ := ang_major (R:=‖w‖)
  apply holo_integral (angF w) (by linarith : 0 < -z.im/4) (ang_meas w) _
    (show Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioo 0 π)) from integrableOn_const (by simp))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro u hu
    apply h w u le_rfl _ x hx
    rw [mem_ball,dist_eq_norm] at hu
    have b := Complex.im_le_norm (u-z)
    rw [Complex.sub_im] at b
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact fun u _ => ang_diff _ _ _ hx

theorem arc_w {z : ℂ} (hz : z.im ≤ 0) (w : ℂ) :
    DifferentiableAt ℂ (fun y => arcF y z) w := by
  obtain ⟨C,_,h⟩ := ang_major (R:=2+‖w‖)
  apply holo_integral (fun y => angF y z) (by norm_num : (0:ℝ)<1) (fun y => ang_meas y z) _
    (show Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioo 0 π)) from integrableOn_const (by simp))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro u hu
    apply h u z _ hz x hx
    rw [mem_ball,dist_eq_norm] at hu
    linarith [norm_le_norm_sub_add u w]
  · exact Eventually.of_forall (fun x y _ => by unfold angF;fun_prop)

end Spec

end Estimate
end MX19
