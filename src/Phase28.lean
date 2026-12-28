import J28
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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
open scoped Interval
def angular (w t x : ℝ) := (Real.cos (w*Real.cos x):ℂ)*angleP t x
def primitiveA (w t x : ℝ) :=
  (Real.sin (w*Real.cos x):ℂ)*angleP t x / (Real.sin x:ℂ)
def residueA (w t x : ℝ) :=
  ((Real.sin (w*Real.cos x):ℂ)*angleP t x) * ((2*orderP t-1)*(Real.cos x:ℂ)) /
    (Real.sin x:ℂ)^2

theorem ang_norm (w t x : ℝ) (hx : x ∈ Set.Ioo 0 π) : ‖angular w t x‖ ≤ 1 := by
  rw [angular,norm_mul,angleP_norm t x hx.1 hx.2,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem d_angular (t x : ℝ) (hx : 0 < Real.sin x) :
    HasDerivAt (angleP t) (angleP t x * (2*orderP t) * Real.cos x / Real.sin x) x := by
  have hp := Complex.ofReal_ne_zero.mpr hx.ne'
  have u := (Real.hasDerivAt_sin x).ofReal_comp
  have e := ((u.clog_real (by exact Or.inl hx)).mul_const (2*orderP t)).cexp
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun y =>
    Complex.exp (Complex.log (Real.sin y:ℂ)*(2*orderP t)))
  · rw [angleP,Complex.cpow_def_of_ne_zero hp]
    convert! e using 1
    ring
  · filter_upwards [Real.continuous_sin.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    rw [angleP,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]

theorem prim_deriv (w t x : ℝ) (hx : 0 < Real.sin x) :
    HasDerivAt (primitiveA w t) (residueA w t x-(w:ℂ)*angular w t x) x := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have u := ((Real.hasDerivAt_cos x).const_mul w).sin.ofReal_comp
  have e := (u.mul (d_angular t x hx)).div (Real.hasDerivAt_sin x).ofReal_comp hn
  convert! e using 1
  unfold residueA angular
  simp only [Pi.mul_apply,Complex.ofReal_mul,Complex.ofReal_neg]
  field_simp
  ring

theorem sine_lower {x d : ℝ} (hd : 0 < d) (hx : x ∈ Set.Icc d (π-d)) :
    d/2 ≤ Real.sin x := by
  have h1 (a : ℝ) (ha : d ≤ a) (hb : a ≤ π/2) : d/2 ≤ Real.sin a := by
    apply le_trans _ (Real.mul_le_sin (by linarith) hb)
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos];nlinarith [Real.pi_le_four]
  rcases le_total x (π/2) with h|h
  · exact h1 x hx.1 h
  · rw [← Real.sin_pi_sub]
    exact h1 _ (by linarith [hx.2]) (by linarith)

theorem prim_est (w t : ℝ) {x d : ℝ} (hd : 0 < d) (hx : x ∈ Set.Icc d (π-d)) :
    ‖primitiveA w t x‖ ≤ 2/d ∧ ‖residueA w t x‖ ≤ (1+4*|t|)*4/d^2 := by
  have h := sine_lower hd hx
  have he : 0 < Real.sin x := by linarith
  have u : ‖(Real.sin (w*Real.cos x):ℂ)*angleP t x‖ ≤ 1 := by
    rw [norm_mul,angleP_norm _ _ (by linarith [hx.1]) (by linarith [hx.2]),mul_one,
      Complex.norm_real,Real.norm_eq_abs];exact Real.abs_sin_le_one _
  have c : ‖(2*orderP t-1)*(Real.cos x:ℂ)‖ ≤ 1+4*|t| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    apply (norm_sub_le ..).trans
    simp [orderP,Real.norm_eq_abs];linarith
  constructor
  · rw [primitiveA,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
    exact (div_le_div₀ zero_le_one u (half_pos hd) h).trans (le_of_eq (by ring))
  · rw [residueA,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,norm_mul]
    apply (div_le_div₀ (by positivity) (mul_le_mul u c (norm_nonneg _) zero_le_one)
      (by positivity) (pow_le_pow_left₀ (half_pos hd).le h 2)).trans
    exact le_of_eq (by ring)

end Spec

end Estimate
end MX19
