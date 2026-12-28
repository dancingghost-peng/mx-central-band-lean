import Ladder25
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


structure Budget (H : ℕ) (U L : ℝ) : Prop where
  sml : soft H U
  big : 1+3^208 ≤ U
  pos : 1 ≤ L
variable {H : ℕ} {U L Y Z R₀ t : ℝ} {j : ℕ} {z : ℂ}

inductive Wave (U L E t : ℝ) (j : ℕ) (h : ℂ) : Prop
  | low (zero : j = 0) (a : Ladder 0 U L (1+|t|) E h)
  | high {σ ev : ℂ} {g : ℝ → ℂ} (o : Ode σ ev g)
      (size : ((2:ℝ)^j)^2 ≤ ‖ev‖) (F : ℕ → ℝ → ℂ)
      (init : pair (F 0) g = h)
      (transfer : ∀ i < 102, Transfer o (F i) (F (i+1)))
      (a : Ladder 102 U L (1+|t|) E (pair (F 102) g))

namespace Budget
variable (b : Budget H U L)
include b in
theorem up : 1 ≤ U := b.sml.big
def plan (E : ℝ) (hE : 0 ≤ E) : Schedule 224 :=
  have := b.up
  have := b.pos
  orders (U^24) (U^104*L^204*E) (by positivity) (by positivity)
theorem osc {E : ℝ} (hE : 0 ≤ E) (h : Wave U L E t j z) :
    Oscillator j (b.plan E hE).n ((b.plan E hE).top t) z := by
  have hd : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg _)
  cases h with
  | low hz a => exact .low hz (a.bound b.big b.pos hd hE (by decide))
  | high o size F init tr a => exact .high o size F init tr (a.bound b.big b.pos hd hE le_rfl)

theorem coeff {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    (a : Tiles μ N) (hn : N ≤ H^16) {E : ℝ} (he : 0 ≤ E) :
    a.shells.count*2*((b.plan E he).B*(b.plan E he).H) ≤ U^132*L^204*E := by
  have h := b.up
  have hl := b.pos
  change a.shells.count*2*(U^104*L^204*E*U^24) ≤ _
  have hc := a.count b.sml hn
  have h₂ : 2 ≤ U := by linarith [b.sml.1]
  apply le_trans (b:=U^3*U*(U^104*L^204*E*U^24))
  · gcongr
  exact le_of_eq (by ring)
end Budget

end Estimate
end MX19
