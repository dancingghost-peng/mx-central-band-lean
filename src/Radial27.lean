import Build27
import KernelPrice27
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

/-- Radial equation in Euler notation for J(4πy) and K(4πy). -/
structure Radial (σ ev : ℂ) (f : ℝ → ℂ) where
  δ : ℝ → ℂ
  first : ∀ y : ℝ, 0 < y → HasDerivAt f (δ y / y) y
  second : ∀ y : ℝ, 0 < y →
    HasDerivAt δ ((ev - σ*(4*π*y)^2)*f y/y) y

def coord (c : ℂ) (f : ℝ → ℂ) (x : ℝ) := c*f (Real.exp x)
variable {σ ev c : ℂ} {f : ℝ → ℂ} {a C : ℝ}
def Radial.log (o : Radial σ ev f) (c : ℂ) : Ode σ ev (coord c f) where
  dg := coord c o.δ
  ddg x := (ev-potential σ x)*coord c f x
  first x := by
    have h := ((o.first _ (Real.exp_pos x)).scomp x (Real.hasDerivAt_exp x)).const_mul c
    have hp := Complex.exp_ne_zero (x:ℂ)
    simpa [coord,Function.comp_def,Complex.real_smul, mul_div_cancel₀ _ hp] using! h
  second x := by
    have h := ((o.second _ (Real.exp_pos x)).scomp x (Real.hasDerivAt_exp x)).const_mul c
    have hp := Complex.exp_ne_zero (x:ℂ)
    simpa [coord,potential,Function.comp_def,Complex.real_smul, mul_div_cancel₀ _ hp,
      mul_left_comm] using! h
  eq x := by ring

def frequency (a t : ℝ) : ℂ := a - 2*π*t*Complex.I
structure RawKernel (a : ℝ) (σ ev : ℂ) (f : ℝ → ℂ) (m : ℂ → ℂ) where
  ode : Radial σ ev f
  int : Integrable (tilt a (fun x => f (Real.exp x)))
  bk313 : ∀ t, 𝓕 (tilt a (fun x => f (Real.exp x))) t = m (frequency a t)

theorem scaled_line {m : ℂ → ℂ} (r : RawKernel a σ ev f m) (hc : ‖c‖ ≤ 1)
    (h : ∀ s : ℂ, s.re = a → ‖m s‖ ≤ C) :
    Integrable (tilt a (coord c f)) ∧ ∀ t, ‖𝓕 (tilt a (coord c f)) t‖ ≤ C := by
  have e : tilt a (coord c f) = fun x => c*tilt a (fun z => f (Real.exp z)) x := by
    funext x;unfold tilt coord;ring
  rw [e]
  refine ⟨r.int.const_mul c,fun t => ?_⟩
  have h' : 𝓕 (fun x => c*tilt a (fun z => f (Real.exp z)) x) t =
      c*m (frequency a t) := by
    rw [← r.bk313, Real.fourier_real_eq,Real.fourier_real_eq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Circle.smul_def,smul_eq_mul];ring
  rw [h',norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h _ (by simp [frequency]))

theorem coord_pair {p : Test} {χ : ℝ → ℂ} (eq : ∀ x, χ (Real.exp x) = p.f x)
    (t : ℝ) (f : ℝ → ℂ) (c : ℂ) :
    pair (oscillate p t).f (coord c f) = c * transform χ t f := by
  rw [pair,transform,pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [oscillate_eq,coord,shiftTest,eq,Real.log_exp]
  ring

end Spec

end Estimate
end MX19
