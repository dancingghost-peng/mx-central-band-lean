import Step27
import Sob27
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

variable {a C U L E B t : ℝ} {σ ev : ℂ} {g : ℝ → ℂ} {p : Test} {j : ℕ}
def derivFee (p : Test) := start p*(1+2*π)^208
structure Window (p : Test) (a C U L E : ℝ) : Prop where
  rate : |a| ≤ 1
  base : derivFee p ≤ U
  size : ∀ x ∈ tsupport p.f, 4*π*Real.exp x ≤ L
  paid : ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ tsupport p.f, Real.exp (-a*x) ≤ B) ∧
    20480*C*lineFee*B ≤ U*E

def ladderOf (w : Window p a C U L E) (hσ : ‖σ‖ ≤ 1)
    (hi : Integrable (tilt a g)) (hb : ∀ t, ‖𝓕 (tilt a g) t‖ ≤ C)
    (n : ℕ) (hn : n ≤ 102) (t : ℝ) :
    Ladder n U L (1+|t|) E (pair (steps σ (oscillate p t) n).f g) where
  J i := normD (steps σ (oscillate p t) i)
  start i he := (start_cost p t i (by omega)).trans (mul_le_mul_of_nonneg_right w.base (by positivity))
  step j _ i _ := by
    apply next_cost (σ:=σ)
    intro x hx
    have hy : x ∈ tsupport p.f :=
      tsupport_mul_subset_left (f:=p.f) (g:=weight 1 (-2*π*t*Complex.I)) (step_supp σ (oscillate p t) j hx)
    rw [potential,norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (Real.exp_pos _)]
    have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
    rw [h4]
    exact (mul_le_of_le_one_left (by positivity) hσ).trans (pow_le_pow_left₀ (by positivity)
      (w.size x hy) _)
  test A ha hd := by
    obtain ⟨B,hB,b,h⟩ := w.paid
    exact (fourth hi hb w.rate ha hB (fun x hx => b _ (tsupport_mul_subset_left (f:=p.f) (g:=weight 1 (-2*π*t*Complex.I))
      (step_supp σ (oscillate p t) n hx))) hd).trans (mul_le_mul_of_nonneg_right h ha)

theorem waveOf (w : Window p a C U L E) (hσ : ‖σ‖ ≤ 1) (o : Ode σ ev g)
    (hi : Integrable (tilt a g)) (hb : ∀ t, ‖𝓕 (tilt a g) t‖ ≤ C)
    (t : ℝ) (ht : j = 0 ∨ ((2:ℝ)^j)^2 ≤ ‖ev‖) :
    Wave U L E t j (pair (oscillate p t).f g) := by
  rcases ht with h|h
  · exact .low h (ladderOf w hσ hi hb 0 (by decide) t)
  · exact .high o h (fun i => (steps σ (oscillate p t) i).f) rfl
      (fun i _ => transfer o (steps σ (oscillate p t) i))
      (ladderOf w hσ hi hb 102 le_rfl t)

end Spec

end Estimate
end MX19
