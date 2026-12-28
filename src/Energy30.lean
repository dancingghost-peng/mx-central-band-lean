import Lift30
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

variable {ev : ℂ} {f : ℝ → ℂ}
def en30 (b : Radial 1 ev f) (x : ℝ) :=
  (4*π)^2 * ‖liftU f x‖^2 + ‖liftV b x‖^2
def den30 (b : Radial 1 ev f) (x : ℝ) :=
  2*Inner.inner ℝ (liftV b x) (ek ev (liftU f x) x)
theorem e_der (b : Radial 1 ev f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (en30 b) (den30 b y) y := by
  convert! ((lift1 b hy).norm_sq.const_mul ((4*π)^2)).add (lift2 b hy).norm_sq using 1
  rw [den30,inner_sub_right,real_inner_smul_right,real_inner_comm (liftU f y) (liftV b y)]
  ring

theorem e_le (b : Radial 1 ev f) {y : ℝ} (hy : 0 < y) :
    den30 b y ≤ en30 b y*(‖ev-1/4‖/y^2) := by
  have h : 1 ≤ (4*π)^2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  rw [den30]
  apply (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [ek,norm_div,norm_mul,norm_pow,Complex.norm_of_nonneg hy.le,en30]
  have e : 2*‖liftV b y‖ * ‖liftU f y‖ ≤ (4*π)^2 * ‖liftU f y‖^2 + ‖liftV b y‖^2 := by
    nlinarith [sq_nonneg (‖liftV b y‖-‖liftU f y‖),
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖liftU f y‖)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right e (by positivity))

def eguard (b : Radial 1 ev f) (x : ℝ) := en30 b x * Real.exp (‖ev-1/4‖/x)
theorem energy_bound (b : Radial 1 ev f) {y : ℝ} (hy : 1 ≤ y) :
    ‖liftU f y‖ ≤ Real.sqrt (eguard b 1) := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have d (x : ℝ) (hx : x ∈ Set.Ici (1:ℝ)) :
      ∃ r : ℝ, HasDerivAt (eguard b) r x ∧ r ≤ 0 := by
    have h : 0 < x := zero_lt_one.trans_le hx
    have q := (((hasDerivAt_const x ‖ev-1/4‖).div (hasDerivAt_id' x) h.ne').exp)
    refine ⟨_,(e_der b h).mul q,?_⟩
    have p := mul_le_mul_of_nonneg_right (e_le b h) (Real.exp_pos (‖ev-1/4‖/x)).le
    simp only [mul_one,zero_mul,zero_sub,neg_div,Pi.div_apply]
    linarith
  have u (x : ℝ) (hx : x ∈ Set.Ici (1:ℝ)) : DifferentiableAt ℝ (eguard b) x :=
    (d _ hx).choose_spec.1.differentiableAt
  have hm := antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
    (fun x hx => (u x hx).continuousAt.continuousWithinAt)
    (fun x hx => (u x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => by obtain ⟨r,p,q⟩ := d x (interior_subset hx);rwa [p.deriv])
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (hm Set.self_mem_Ici hy hy)
  unfold eguard en30
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀
    (by linarith [Real.two_le_pi]))).trans (le_add_of_nonneg_right (sq_nonneg _))

end Spec

end Estimate
end MX19
