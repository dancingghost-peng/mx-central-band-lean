import Paid67
open Finset Filter
noncomputable section
namespace MX67S
open MX67 MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

open MeasureTheory FourierTransform
variable {χ : ℝ → ℂ} {sg : ℤ} {j : ℕ}

open MX49
theorem projected67 {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Supply N B W A L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      L ≤ (H:ℝ)^(δ/100) → (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H →
      (sg=1 ∨ sg= -1) → ∀ {a b k U z : ℕ} {E : Finset (ℕ × ℕ)},
      Plane58 a b k U z E D → ∀ (f : ℕ × ℕ → ℂ) (u : ℕ → ℂ) (w : Plane),
      (∀ x ∈ E, ‖f x‖ ≤ 1) → (∀ l ∈ S, ‖u l‖ ≤ 1) →
      ‖auxSum W B A sg D S (MX58.project a b k U E f) u (modulate (phi K P) (w 0))‖ ≤
      freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        Real.sqrt ((1+Z/P)*detBill D b k U z*((1+F/N)*S.card)) := by
  filter_upwards [paid67 hd] with H ha
  intro N B W P A D S Z F L η sg K ξ r h hl ht hm hs a b k U z E p f u w hf hu
  have hb := MX58.projection p f hf
  have hc : MX58.energy S u ≤ S.card := by
    apply (sum_le_sum (s:=S) (fun l e => pow_le_pow_left₀ (norm_nonneg _) (hu l e) 2)).trans
    simp
  have hh := mother_nn
  have hw : 0 ≤ freeCost w := by unfold freeCost;positivity
  have hr := lower_ram h
  have hz := h.left.1
  have hy := h.right.1
  have he := MX58.energy_nn S u
  have hn := (MX58.energy_nn ..).trans hb
  apply (ha K r h hl ht hm hs (MX58.project a b k U E f) u w).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold MX58.budget MX58.shape
  exact Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity) (by positivity))

end MX67S
