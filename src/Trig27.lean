import Gamma27
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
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

def cosSq (x : ℝ) := Real.cos x ^ 2
def halfArc := Set.Ioo 0 (π/2)
theorem trig_image : cosSq '' halfArc = Set.Ioo (0:ℝ) 1 := by
  have hp := Real.pi_pos
  have ha : StrictAntiOn cosSq (Set.Icc 0 (π/2)) := by
    intro x hx y hy h
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    have a := Real.strictAntiOn_cos (show x ∈ Set.Icc 0 π from ⟨hx0,by linarith⟩)
      (show y ∈ Set.Icc 0 π from ⟨hy0,by linarith⟩) h
    exact pow_lt_pow_left₀ a (Real.cos_nonneg_of_mem_Icc ⟨by linarith,hy1⟩) (by decide : 2 ≠ 0)
  have hb : cosSq (π/2) = 0 := by simp [cosSq]
  have hc : cosSq 0 = 1 := by simp [cosSq]
  ext y
  constructor
  · rintro ⟨x,⟨e,f⟩,rfl⟩
    have m : x ∈ Set.Icc 0 (π/2) := ⟨e.le,f.le⟩
    exact ⟨hb ▸ ha m (Set.right_mem_Icc.mpr (by positivity)) f,
      hc ▸ ha (Set.left_mem_Icc.mpr (by positivity)) m e⟩
  · rintro ⟨l,u⟩
    have ht : y ∈ Set.Ioo (cosSq (π/2)) (cosSq 0) := by rw [hb,hc];exact ⟨l,u⟩
    exact intermediate_value_Ioo' (by positivity : (0:ℝ) ≤ π/2)
      (show ContinuousOn cosSq _ from (show Continuous cosSq by unfold cosSq; fun_prop).continuousOn) ht

theorem trig_inj : Set.InjOn cosSq halfArc := by
  intro x hx y hy h
  have hp := Real.pi_pos
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  have x0 := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith,b⟩
  have y0 := Real.cos_pos_of_mem_Ioo (x:=y) ⟨by linarith,d⟩
  unfold cosSq at h
  apply Real.strictAntiOn_cos.injOn ⟨a.le,by linarith⟩ ⟨c.le,by linarith⟩
  nlinarith

theorem jacobi (F : ℝ → ℂ) :
    (∫ u in Set.Ioo (0:ℝ) 1, F u) = ∫ x in halfArc,
      (↑(2*Real.cos x*Real.sin x):ℂ)*F (cosSq x) := by
  have hd : ∀ x ∈ halfArc, HasDerivWithinAt cosSq (-(2*Real.cos x*Real.sin x)) halfArc x := by
    intro x _
    apply HasDerivAt.hasDerivWithinAt
    simpa [cosSq,mul_assoc] using! (Real.hasDerivAt_cos x).pow 2
  rw [← trig_image,integral_image_eq_integral_abs_deriv_smul (show MeasurableSet halfArc from measurableSet_Ioo) hd trig_inj F]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet halfArc from measurableSet_Ioo)] with x hx
  have hp := Real.pi_pos
  obtain ⟨l,r⟩ := hx
  have := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith,r⟩
  have := Real.sin_pos_of_pos_of_lt_pi l (by linarith)
  rw [abs_neg,abs_of_pos (by positivity : 0 < 2*Real.cos x*Real.sin x),Complex.real_smul]

end Spec

end Estimate
end MX19
