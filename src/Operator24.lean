import Scale24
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


/-- In the variable u=log y the J and K potentials are ±(4π exp u)^2.
The kernel includes the spectral normalization, which is constant in u. -/
def potential (σ : ℂ) (x : ℝ) : ℂ := σ*(4*π*(Real.exp x:ℂ))^2
def pair (f g : ℝ → ℂ) := ∫ x : ℝ, f x*g x
structure Ode (σ ev : ℂ) (g : ℝ → ℂ) where
  dg : ℝ → ℂ
  ddg : ℝ → ℂ
  first : ∀ x, HasDerivAt g (dg x) x
  second : ∀ x, HasDerivAt dg (ddg x) x
  eq : ∀ x, ddg x + potential σ x * g x = ev * g x

structure Transfer {σ ev : ℂ} {g : ℝ → ℂ} (o : Ode σ ev g) (f h : ℝ → ℂ) where
  df : ℝ → ℂ
  ddf : ℝ → ℂ
  first : ∀ x, HasDerivAt f (df x) x
  second : ∀ x, HasDerivAt df (ddf x) x
  next : ∀ x, h x = ddf x + potential σ x * f x
  i0 : Integrable (f*g)
  i1 : Integrable (df*g)
  i2 : Integrable (ddf*g)
  i3 : Integrable (df*o.dg)
  i4 : Integrable (f*o.dg)
  i5 : Integrable (f*o.ddg)
  ip : Integrable (fun x => potential σ x * f x * g x)

variable {σ ev : ℂ} {f h g : ℝ → ℂ} {o : Ode σ ev g}
theorem Transfer.shift (d : Transfer o f h) : pair h g = ev * pair f g := by
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => d.second x)
    (fun x _ => o.first x) d.i3 d.i2 d.i1
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => d.first x)
    (fun x _ => o.second x) d.i5 d.i3 d.i4
  rw [h₁,neg_neg] at h₂
  have i₂ : Integrable (fun x => d.ddf x*g x) := d.i2
  have i₅ : Integrable (fun x => f x*o.ddg x) := d.i5
  unfold pair
  simp only [d.next,add_mul]
  rw [integral_add i₂ d.ip,← h₂,← integral_add i₅ d.ip,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he := congrArg (fun z : ℂ => f x*z) (o.eq x)
  linear_combination he

/-- The low shell only uses the zeroth transform. At positive heights
the terminal transform is bounded at the last differentiated test. -/
inductive Oscillator (i n : ℕ) (top : ℝ) (h : ℂ) : Prop
  | low (zero : i = 0) (bound : ‖h‖ ≤ top)
  | high {σ ev : ℂ} {g : ℝ → ℂ} (o : Ode σ ev g)
      (size : ((2:ℝ)^i)^2 ≤ ‖ev‖) (F : ℕ → ℝ → ℂ)
      (init : pair (F 0) g = h)
      (transfer : ∀ j < n, Transfer o (F j) (F (j+1)))
      (last : ‖pair (F n) g‖ ≤ top)

theorem Oscillator.decay {i n : ℕ} {top : ℝ} {z : ℂ} (d : Oscillator i n top z) :
    ‖z‖ ≤ top / ((2:ℝ)^i)^(2*n) := by
  cases d with
  | low zero bound => simpa [zero] using bound
  | @high σ ev g o size F init tr last =>
    apply Steps.decay
    refine ⟨fun j => pair (F j) g, init, ?_, last⟩
    intro j hj
    rw [(tr j hj).shift,norm_mul]
    exact mul_le_mul_of_nonneg_right size (norm_nonneg _)

end Estimate
end MX19
