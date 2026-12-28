import Block24
import Range24
import Finish23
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

theorem original_to_eight {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n p m : ℕ) (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (s : ∀ j : ℕ, j ∈ Finset.range (n+1) → ∀ neg : Bool, RealBlock (t.chart a w j neg) p μ)
    (hs : ∀ j hj neg, AEStronglyMeasurable (s j hj neg).spectra.price volume) :
    ‖t.originalBlock h R N W‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
       ∑ j ∈ (Finset.range (n+1)).attach,
         ((s j.val j.property false).cost +
          (s j.val j.property true).cost)) := by
  have h₁ := t.spectral a w sm hp hr hi n p m hj (fun j h neg => (s j h neg).spectra)
    (fun j h neg => ((s j h neg).pay (hs _ _ _)).1)
  refine h₁.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  apply sum_le_sum
  intro j _
  exact add_le_add ((s j.val j.property false).pay (hs _ _ _)).2
    ((s j.val j.property true).pay (hs _ _ _)).2
end Estimate
end MX19
