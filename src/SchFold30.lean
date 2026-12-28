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

def shx (a u : ℝ) := a*Real.exp u
def shv (v : ℂ) (a u : ℝ) := (shx a u:ℂ) * sch v (a^2) (shx a u)
theorem sch_sub {a : ℝ} (ha : 0 < a) (v : ℂ) :
    Integrable (shv v a) ∧ (∫ u, shv v a u) = intK v (a^2) := by
  have hd (u : ℝ) : HasDerivAt (shx a) (shx a u) u := (Real.hasDerivAt_exp u).const_mul _
  have hi : Set.InjOn (shx a) Set.univ :=
    fun _ _ _ _ he => Real.exp_injective (mul_left_cancel₀ ha.ne' he)
  have he : shx a '' Set.univ = Set.Ioi 0 := by
    ext y;constructor
    · rintro ⟨x,_,rfl⟩;exact mul_pos ha (Real.exp_pos _)
    · intro h;have hp : 0 < y := h
      exact ⟨Real.log (y/a),mem_univ _,by rw [shx,Real.exp_log (by positivity),mul_div_cancel₀ _ ha.ne']⟩
  have e : shv v a = fun x => |shx a x| • sch v (a^2) (shx a x) := by
    funext x;rw [abs_of_pos (show 0 < shx a x from mul_pos ha (Real.exp_pos _)),Complex.real_smul];rfl
  rw [e,← integrableOn_univ,← setIntegral_univ,
    ← integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hd x).hasDerivWithinAt) hi,
    ← integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hd x).hasDerivWithinAt) hi,he]
  exact ⟨sch_int v (by positivity),rfl⟩

theorem shv_eq {a : ℝ} (ha : 0 < a) (v : ℂ) (u : ℝ) :
    shv v a u = pl a v * (Real.exp (-(2*a)*Real.cosh u):ℂ)*Complex.exp (v*u) := by
  have h : 0 < shx a u := mul_pos ha (Real.exp_pos _)
  have e : lx 1 (shx a u) * lx (a^2) (shx a u)⁻¹ = (Real.exp (-(2*a)*Real.cosh u):ℂ) := by
    rw [lx,lx,← Complex.exp_add,Real.cosh_eq,Real.exp_neg,Complex.ofReal_exp,shx]
    congr 1;push_cast
    have hn := Complex.ofReal_ne_zero.mpr ha.ne'
    have ht := Complex.exp_ne_zero (u:ℂ)
    field_simp;ring
  have q : pl (shx a u) (v-1) * (shx a u:ℂ) = pl a v * Complex.exp (v*u) := by
    rw [← pmul h,sub_add_cancel,pl,shx,Real.log_mul ha.ne' (Real.exp_pos _).ne',
      Real.log_exp,Complex.ofReal_add,mul_add,Complex.exp_add];rfl
  rw [shv,sch,lk,← e]
  linear_combination (norm := ring) lx 1 (shx a u) * lx (a^2) (shx a u)⁻¹ * q

end Spec

end Estimate
end MX19
