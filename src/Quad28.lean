import Coeff28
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

def sqY (y : ℝ) := (2*π*y)^2
def dyY (y : ℝ) := 2*(2*π)^2*y
theorem sq_change {f g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioi 0))
    (h : ∀ y, 0 < y → (dyY y:ℂ) * f (sqY y) = g y) :
    IntegrableOn f (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0:ℝ), f x) = ∫ y in Set.Ioi (0:ℝ), g y := by
  have hd (y : ℝ) : HasDerivAt sqY (dyY y) y := by
    have d := ((hasDerivAt_id' y).const_mul (2*π)).pow 2
    convert d using 1
    all_goals first | rfl | (norm_num [dyY]; ring)
  have hi : Set.InjOn sqY (Set.Ioi 0) := by
    intro x hx y hy he
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have u := congrArg Real.sqrt he
    rw [sqY,sqY,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)] at u
    exact mul_left_cancel₀ (by positivity : 2*π ≠ 0) u
  have he : sqY '' (Set.Ioi 0) = Set.Ioi 0 := by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' : 0 < x := hx
      show 0 < (2*π*x)^2;positivity
    · intro h
      have hy : 0 < y := h
      refine ⟨Real.sqrt y/(2*π),show 0 < Real.sqrt y/(2*π) by positivity,?_⟩
      rw [sqY,mul_div_cancel₀ _ (by positivity),Real.sq_sqrt hy.le]
  have heq : (fun y => |dyY y| • f (sqY y)) =ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    rw [abs_of_pos (by unfold dyY;positivity : 0 < dyY y),Complex.real_smul,h y hy']
  rw [← he,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (hd y).hasDerivWithinAt) hi,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun y _ => (hd y).hasDerivWithinAt) hi]
  exact ⟨hg.congr heq.symm,(integral_congr_ae heq).trans (by rw [he])⟩

end Spec

end Estimate
end MX19
