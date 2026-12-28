import KForm30
import KJoint30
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

theorem sq_back {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0))
    (h : ∀ y, 0 < y → (dyY y:ℂ) * f (sqY y) = g y) :
    IntegrableOn g (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0:ℝ), f x) = ∫ y in Set.Ioi (0:ℝ), g y := by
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
  have q := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (hd y).hasDerivWithinAt) hi f
  have u := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (hd y).hasDerivWithinAt) hi f
  rw [he] at q u
  exact ⟨(q.mp hf).congr heq,u.trans (integral_congr_ae heq)⟩

theorem k_dy (v s : ℂ) (y : ℝ) (hy : 0 < y) :
    (dyY y:ℂ) * (intK v (sqY y) * pl (sqY y) ((s-v)/2-1)) =
    (4 * pl (2*π) s) * densityM (KK v) s y := by
  have hp : 0 < 2*π*y := by positivity
  have e : pl (2*π*y) (s-2) = (pl (2*π) s * pl y s) / (↑(2*π*y:ℝ):ℂ)^2 := by
    rw [sub_eq_add_neg,← pl_mul,pl_neg,show (2:ℂ) = ↑(2:ℕ) by norm_num,pl_nat hp,
      div_eq_mul_inv]
    have z : pl (2*π*y) s = pl (2*π) s * pl y s := by
      rw [pl,pl,pl,← Complex.exp_add,Real.log_mul (by positivity) hy.ne',
        Complex.ofReal_add,mul_add]
    rw [z]
  rw [intK_eq v hy,ray,pl_sqY,mul_right_comm (2*pl (2*π*y) v) (KK v y),
    mul_assoc (2:ℂ) (pl _ _),pl_mul,show v+2*((s-v)/2-1) = s-2 by ring,e,densityM]
  change _ = (4*pl (2*π) s)*(_ * pl y s / (y:ℂ))
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold dyY
  push_cast;field_simp;ring

theorem k_mell {v s : ℂ} (ha : 0 < ((s+v)/2).re) (hb : 0 < ((s-v)/2).re) :
    IntegrableOn (densityM (KK v) s) (Set.Ioi 0) ∧
    momentM (KK v) s = powerPi s * Complex.Gamma ((s+v)/2)*Complex.Gamma ((s-v)/2)/4 := by
  have h : v+(s-v)/2 = (s+v)/2 := by ring
  obtain ⟨hi,eq⟩ := kp_eval (ν:=v) hb (by rw [h];exact ha)
  obtain ⟨hu,e⟩ := sq_back hi (g:=fun y => (4*pl (2*π) s)*densityM (KK v) s y) (k_dy v s)
  have hn := pl_ne (2*π) s
  have hne : (4:ℂ)*pl (2*π) s ≠ 0 := mul_ne_zero (by norm_num) hn
  rw [eq,h,integral_const_mul] at e
  constructor
  · exact (integrable_const_mul_iff hne.isUnit (densityM (KK v) s)).mp hu
  · apply mul_left_cancel₀ hne
    rw [momentM,← e,powerPi,← pl_pow (by positivity : 0 < 2*π),pl_neg]
    field_simp

end Spec

end Estimate
end MX19
