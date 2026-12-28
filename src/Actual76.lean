import Bands76
import Scale76
import Choice76
import Central76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

open MX48 (moduli bands band)

def total (H X d : ℕ) (B : ℝ) :=
  let L := logScale H
  expense H X (2^d) (2*2^d) (fl (s0 L)) (fl (a0 L)) (fl (b0 L)) (fl (c0 L))
    (k0 L) 84 (fl (s0 L)) B

theorem actual76 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t B (band (moduli H X B) d) ≤ total H X d B := by
  filter_upwards [MX53.room53,choose76 B,central76 wei ls sw] with H h g hc
  intro X t d hx hu ht hd
  have f := framed h rfl g
  obtain ⟨hl,hr⟩ := window h hd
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

end MX76
