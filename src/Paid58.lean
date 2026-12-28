import Physical58
import Witness55
open Finset Filter
noncomputable section
namespace MX58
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

theorem priced (h : 1 ≤ (H:ℝ)) (hL : 1 ≤ L) (he : 0 < δ)
    (hl : L ≤ (H:ℝ)^(δ/100)) {r : ℝ} (hr : 0 ≤ r) :
    L^12 * kernelFee δ H r ≤ (H:ℝ)^δ * (1+r^(7/64:ℝ)) := by
  have hp := zero_lt_one.trans_le h
  rw [fee_power h,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ L) hl 12)
    (by positivity : (0:ℝ) ≤ (H:ℝ)^(δ*(308/600)))).trans
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  linarith

def freeCost (w : Plane) := (4^208*lineMass mother 208*(1+‖w‖)^208)*9216
theorem mother_nn : 0 ≤ lineMass mother 208 := by
  unfold lineMass
  exact integral_nonneg (fun t => by positivity)

/-- The H^δ version of (13.1), with a uniform choice of the threshold. -/
theorem paid58 (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Trace N B W L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      L ≤ (H:ℝ)^(δ/100) → (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H →
      (sg=1 ∨ sg= -1) → ∀ (v u : ℕ → ℂ) (w : Plane),
      ‖auxSum W B A sg D S v u (modulate (phi K P) (w 0))‖ ≤
      freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        budget P N Z F D S v u := by
  filter_upwards [physical58 hd,eventually_ge_atTop (1:ℕ)] with H ht hh
  intro N B W P A D S Z F L η sg K ξ a h hl h₁ h₂ hs v u w
  have hv := priced (by exact_mod_cast hh : 1 ≤ (H:ℝ)) h.one hd hl (by positivity : 0 ≤ (ξ^2)⁻¹)
  have hz : 0 ≤ budget P N Z F D S v u := by unfold budget;positivity
  have hm := mother_nn
  have hc : 0 ≤ freeCost w := by unfold freeCost;positivity
  have he := lower_ram h
  apply (ht K a h h₁ h₂ hs v u w).trans
  let C := freeCost w*Real.sqrt B*ram A*budget P N Z F D S v u
  have hc' : 0 ≤ C := by unfold C;positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv hc').trans (le_of_eq (by unfold C; ring)))
  exact le_of_eq (by unfold C freeCost; ring)

theorem route_margin {a z : ℝ} (h : MX55.routeT a z) (hz : 13/100 ≤ z)
    (hs : δ ≤ 1/3200) :
    let f := min a (1-a+z) - 1/2
    7/64 + 3*z/2 + f/2 - 1/2 + δ < -1/3200 ∧
    7/64 + (3/2+7/64)*z - 1/2 + δ < -13/3200 := by
  dsimp only
  have ht := (MX55.t_margins h hz).2.2.2.2.2.2
  constructor <;> linarith [MX55.t_small h]

end MX58
