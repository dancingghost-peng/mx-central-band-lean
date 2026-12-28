import Chart25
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


open Bands23 Track23
variable {C : Finset Four} {Q : Finset ℕ} {b : Strip23} (t : Track23 b)
variable {S : Finset ℕ} (a : Bands23) (w : Windows (b:=b) S)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : ℕ} {ε β : ℝ} {q : Test} {p : Bool → Mother} {Q₀ : ℝ}

def threshold (p : Bool → Mother) (q : Test) :=
  max (Chart.price (p false) q) (Chart.price (p true) q)
theorem thresholds (p : Bool → Mother) (q : Test) (he : 0 < ε) (hb : 0 ≤ β) :
    ∀ᶠ H : ℕ in atTop, 1 ≤ (H:ℝ) ∧ (∀ neg, Chart.price (p neg) q ≤ slack ε H) ∧
      Budget H (slack ε H) (spread ε β H) := by
  filter_upwards [ready he hb (threshold p q)] with H h
  refine ⟨h.1,?_,h.2.2⟩
  intro neg
  cases neg
  · exact (max_le_iff.mp h.2.1).1
  · exact (max_le_iff.mp h.2.1).2

theorem all_windows {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (he : 0 < ε) (hH : 1 ≤ (H:ℝ))
    (e : Budget H (slack ε H) (spread ε β H))
    (hc : ∀ neg, Chart.price (p neg) q ≤ slack ε H)
    (s : ∀ j : ℕ, j ∈ Finset.range (n+1) → ∀ neg : Bool,
      Chart (t.chart a w j neg) (p neg) q e Q₀ μ)
    (hs : ∀ j hj neg, (s j hj neg).measurable (hc neg)) :
    ‖t.originalBlock h R N W‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
       (H:ℝ)^(ε+(431:ℕ)*β) * ∑ j ∈ (Finset.range (n+1)).attach,
         ((s j.val j.property false).reference +
          (s j.val j.property true).reference)) := by
  have h₁ := original_to_eight t a w sm hp hr hi n 224 m hj
    (fun j h neg => ((s j h neg).window (hc neg)).data) hs
  refine h₁.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_add]
  have h₂ (neg : Bool) :
      ((s j.val j.property neg).window (hc neg)).data.cost ≤
      (H:ℝ)^(ε+(431:ℕ)*β)*(s j.val j.property neg).reference := by
    let c := (s j.val j.property neg).window (hc neg)
    exact c.value.trans (mul_le_mul_of_nonneg_right (absorb he hH (by decide)) c.main_nn)
  exact add_le_add (h₂ false) (h₂ true)

end Estimate
end MX19
