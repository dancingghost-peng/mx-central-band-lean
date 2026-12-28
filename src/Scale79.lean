import Charge79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX69 (count)
open MX77 (lower y0)
def powerSW : ℝ := 8000000000000
def SW : Prop := ∀ᶠ u : ℕ in atTop,
  ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ log u ^ powerSW →
    ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
      |(count u r:ℝ)-b| ≤ (u:ℝ)/(log u ^ powerSW)

theorem log_axis : ∀ᶠ H : ℕ in atTop, ∀ u : ℕ, y0 H ≤ u →
    logScale H ^ (4000:ℝ) ≤ log u ^ powerSW := by
  filter_upwards [MX53.room53,((tendsto_rpow_atTop (by norm_num [lower] :
    0 < lower/2)).comp MX76.grow76).eventually (eventually_ge_atTop 2)]
    with H h hh
  intro u hu
  let V := logScale H^(lower/2)
  change 2 ≤ V at hh
  have ha : exp (logScale H^lower-1) ≤ (u:ℝ) :=
    (MX76.largefl (Real.rpow_nonneg h.pos.le _)).trans (Nat.cast_le.mpr hu)
  have hb := log_le_log (exp_pos _) ha
  rw [log_exp] at hb
  have hp := h.pos
  have hv : V^2 = logScale H^lower := by
    unfold V
    rw [sq,←Real.rpow_add hp,add_halves]
  have hu' : V ≤ log u := by nlinarith
  apply le_trans _ (Real.rpow_le_rpow (by linarith : 0 ≤ V) hu' (by norm_num [powerSW]))
  unfold V
  rw [←Real.rpow_mul hp.le,show lower/2 * powerSW = 4000 by norm_num [lower,powerSW]]

def prefixes (H : ℕ) := ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ gate H →
  ∀ u : ℕ, y0 H ≤ u → ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
      |(count u r:ℝ)-b| ≤ (u:ℝ)/logScale H^(4000:ℝ)
theorem scaled (sw : SW) : ∀ᶠ H : ℕ in atTop, prefixes H := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp sw
  filter_upwards [MX53.room53,log_axis,MX78.y_grows 1,
    MX76.grow76.eventually (eventually_ge_atTop (U:ℝ))] with H h ha hb hu
  intro d hd hg u hy
  rw [Real.rpow_one] at hb
  have hh : U ≤ u := Nat.cast_le.mp (hu.trans (hb.trans (Nat.cast_le.mpr hy)))
  have hv := ha u hy
  obtain ⟨b,hb⟩ := hU u hh d hd (hg.trans
    ((Real.rpow_le_rpow_of_exponent_le h.oneL (by norm_num : (600:ℝ) ≤ 4000)).trans hv))
  exact ⟨b,fun r hr => (hb r hr).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h.pos _) hv)⟩

end MX79

