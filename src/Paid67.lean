import Main67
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
variable {δ : ℝ} {H : ℕ}

theorem price67 (h : 1 ≤ (H:ℝ)) (hL : 1 ≤ L) (he : 0 < δ)
    (h4 : 4 ≤ (H:ℝ)^(δ/10)) (hl : L ≤ (H:ℝ)^(δ/100)) {r : ℝ} (hr : 0 ≤ r) :
    (4*L^25) * kernelFee δ H r ≤ (H:ℝ)^δ * (1+r^(7/64:ℝ)) := by
  have hp := zero_lt_one.trans_le h
  rw [fee_power h,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h4
    (pow_le_pow_left₀ (by linarith : 0 ≤ L) hl 25) (by positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ (H:ℝ)^(δ*(308/600)))).trans
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  linarith

theorem paid67 (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Supply N B W A L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      L ≤ (H:ℝ)^(δ/100) → (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H →
      (sg=1 ∨ sg= -1) → ∀ (v u : ℕ → ℂ) (w : Plane),
      ‖auxSum W B A sg D S v u (modulate (phi K P) (w 0))‖ ≤
      freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        MX58.budget P N Z F D S v u := by
  have he := (tendsto_rpow_atTop (show 0 < δ/10 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [physical67 hd,eventually_ge_atTop (1:ℕ),he.eventually (eventually_ge_atTop 4)]
    with H ht hh h4
  intro N B W P A D S Z F L η sg K ξ a h hl h₁ h₂ hs v u w
  have hv := price67 (by exact_mod_cast hh : 1 ≤ (H:ℝ)) h.one hd h4 hl (by positivity : 0 ≤ (ξ^2)⁻¹)
  have hz : 0 ≤ MX58.budget P N Z F D S v u := by unfold MX58.budget;positivity
  have hm := mother_nn
  have hc : 0 ≤ freeCost w := by unfold freeCost;positivity
  have he := lower_ram h
  apply (ht K a h h₁ h₂ hs v u w).trans
  let C := freeCost w*Real.sqrt B*ram A*MX58.budget P N Z F D S v u
  have hc' : 0 ≤ C := by unfold C;positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv hc').trans (le_of_eq (by unfold C; ring)))
  exact le_of_eq (by unfold C freeCost; ring)

end MX67S
