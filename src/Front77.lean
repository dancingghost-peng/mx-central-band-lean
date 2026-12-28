import Broad77
import Exit77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX76 (Scales cubeless expense residual base decompose choose76 total framed from_box guard
  band_box quota environs price_quota totalU actual_u)

theorem wideTotal (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X (breadth H)) →
    absolute H X t (breadth H) (band (moduli H X (breadth H)) d) ≤ total H X d (breadth H) := by
  filter_upwards [MX53.room53,expanded,central77 wei ls sw] with H h gg hc
  let B := breadth H
  have g := gg.2
  intro X t d hx hu ht hd
  have f := framed h rfl g
  obtain ⟨hl,hr⟩ := MX76.window h hd
  have sc := from_box f g g.tiny
    ((exp_le_exp.mpr (by linarith [f.nn] : logScale H/2-guard (logScale H) B ≤
      logScale H/2 - |B| * log (logScale H) - 1)).trans hl)
    (hr.trans (exp_le_exp.mpr (by linarith [f.nn] :
      logScale H/2 + |B| * log (logScale H) + 1 ≤ logScale H/2 + guard (logScale H) B)))
    (by positivity)
  apply hc hx hu ht sc (fun _ hh => (band_box hh).1) (fun _ hh => (band_box hh).2.1)
    (fun _ hh => (band_box hh).2.2.1)
  intro q hh
  have he := abs_le.mp ((band_box hh).2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (log_nonneg h.oneL)))
  linarith [f.nn,f.size,h.large]

theorem widePower (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X (breadth H)) →
    absolute H X t (breadth H) (band (moduli H X (breadth H)) d) ≤ (H:ℝ) / logScale H^(9/4:ℝ) := by
  filter_upwards [expanded,wideTotal wei ls sw] with H h a
  obtain ⟨e,g⟩ := h
  intro X t d hx hu ht hd
  have ha := (totalU e hx hu (actual_u e.room g hd)).le
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv] at ha
  exact (a hx hu ht hd).trans ha


end MX77
