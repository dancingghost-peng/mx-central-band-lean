import Sign83
import Compress83
import Drift83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def printed (X : ℕ) (C D Y R S₀ : ℝ) (K : Finset Key) (F : Key → ℂ) :=
  (X:ℝ)^MX82.theta * (∑ m ∈ supportedDiv X Y, (m:ℝ)^MX82.theta *
    part83 X C D Y R S₀ m * l2 (divKeys K m) (F ∘ timesKey m)) +
    tailFee C D Y R S₀ * l2 K F

/-- External special case of ABL Thm 2.3 in positive numerator coordinates.
    Here θ in the Lean expression is the doubled exponent.
    All five lengths, the shift and the array vary after the constant is fixed. -/
def Positive83 : Prop :=
  ∃ C₀ : ℝ, 0≤C₀ ∧
  ∀ (X : ℕ) (C D Y R S₀ : ℝ) (K : Finset Key) (F : Key → ℂ),
    0<X → 1≤C → 1≤D → 1≤Y → 1≤R → 1≤S₀ →
    PaperSupport X R S₀ Y true K →
    ‖five X (1,D,C) K F‖^2 ≤ MX82.loss (1/100000) C₀ X C D Y R S₀ *
      printed X C D Y R S₀ K F

theorem printed_eq (X : ℕ) (C D Y R S₀ : ℝ) (K : Finset Key) (F : Key → ℂ) :
    printed X C D Y R S₀ K F =
      published X C D Y R S₀ (supportedDiv X Y) K F := by
  simp only [printed,compressed,published]

theorem mirror (X : ℕ) (C D Y R S₀ : ℝ) (K : Finset Key) (F : Key → ℂ) :
    printed X C D Y R S₀ (K.image flipKey) (flipWeight F) =
      printed X C D Y R S₀ K F := by
  simp only [printed_eq,published,flip_l2,flip_restricted]

theorem signed_input (h : Positive83) : Analytic83 := by
  obtain ⟨C₀,hc,h⟩ := h
  refine ⟨C₀,hc,?_⟩
  intro X C D Y R S₀ sg K F hx hC hD hY hR hS hs
  cases sg
  · have hi := h X C D Y R S₀ _ (flipWeight F) hx hC hD hY hR hS (flip_support hs)
    rw [flip_five,RCLike.norm_conj,mirror,printed_eq] at hi
    exact hi
  · rw [←printed_eq]
    exact h X C D Y R S₀ K F hx hC hD hY hR hS hs

theorem direct83 (B : ℝ) (sw : SW) (hp : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      drift H X t Q ≤ 2 * (H/logScale H^(9/4:ℝ)) :=
  drift83 B sw (signed_input hp)

end MX83

