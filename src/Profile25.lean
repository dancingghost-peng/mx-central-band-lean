import Product25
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


open scoped SchwartzMap
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
structure Profile (I : Type) [NormedAddCommGroup I] [NormedSpace ℝ I] where
  pars : Set I
  box : Set Plane
  ck : IsCompact pars
  cb : IsCompact box
  A : I × Plane → ℂ
  p : I × Plane → ℝ
  u : I × Plane → ℝ
  v : I × Plane → ℝ
  a : ContDiff ℝ ∞ A
  phase : ContDiff ℝ ∞ p
  one : ContDiff ℝ ∞ u
  two : ContDiff ℝ ∞ v
  g : 𝓢(ℝ,ℂ)
  h : 𝓢(ℝ,ℂ)

namespace Profile
variable (b : Profile I)
def eval (L : ℝ) (x : I × Plane) :=
  b.A x * b.g (L*b.u x) * b.h (L*b.v x) * char25 (L*b.p x)
theorem deriv : Jets (b.pars ×ˢ b.box) b.eval :=
  let k := b.ck.prod b.cb
  ((Jets.fixed k b.a |>.mul (Jets.osc k b.one (schwartz_line b.g))).mul
    (Jets.osc k b.two (schwartz_line b.h))).mul (Jets.osc k b.phase char_line)

def Sample (L : ℝ) (f : 𝓢(Plane,ℂ)) :=
  ∃ i ∈ b.pars, ∃ c : Plane, tsupport (⇑f) ⊆ (fun x => x+c) ⁻¹' b.box ∧
    ∀ x, f x = b.eval L (i,x+c)

theorem at_order (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ f, b.Sample L f → (∫ x : Plane, ‖iteratedFDeriv ℝ n f x‖) ≤ C*L^n := by
  obtain ⟨C,hC,h⟩ := b.deriv.2 n
  refine ⟨volume.real b.box*C,by positivity,?_⟩
  intro L hl f hf
  obtain ⟨i,hi,c,hc,he⟩ := hf
  have hm := b.cb.measurableSet
  have hint : Integrable (b.box.indicator (fun _ => C*L^n)) volume :=
    (integrableOn_const b.cb.measure_lt_top.ne).integrable_indicator hm
  have ht := hint.comp_add_right c
  apply le_trans (b:=∫ x : Plane, b.box.indicator (fun _ => C*L^n) (x+c))
  · have hi' : Integrable (fun x : Plane => ‖iteratedFDeriv ℝ n f x‖) volume := by
      simpa using f.integrable_pow_mul_iteratedFDeriv volume 0 n
    apply integral_mono hi' ht
    intro x
    dsimp only
    by_cases hx : x+c ∈ b.box
    · rw [Set.indicator_of_mem hx,show (⇑f) = fun z => b.eval L (i,z+c) from funext he]
      have eq := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=fun z => b.eval L (i,z)) n c x
      rw [eq]
      exact (restrict_deriv (b.deriv.1 L) i (x+c) n).trans (h L hl _ ⟨hi,hx⟩)
    · have hz : iteratedFDeriv ℝ n f x = 0 := by
        by_contra hn
        exact hx (hc (support_iteratedFDeriv_subset (𝕜:=ℝ) n hn))
      rw [Set.indicator_of_notMem hx,hz,norm_zero]
  rw [integral_add_right_eq_self,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_assoc]
end Profile
end Estimate
end MX19
