import Source25
import Translate25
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X P s r m : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z : ℝ}
variable {F : Sheet} {a : ℕ → ℂ} {φ : Test}
structure Row (X P s r : ℕ) (sgn : ℤ) (D S : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (Y Z : ℝ) {H : ℕ} {U L E : ℝ} (b : Budget H U L) (he : 0 ≤ E) (μ : Measure Ω) where
  cutoff : ℝ → ℂ
  loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff
  A : ℝ → Ω → ℕ → ℕ → ℂ
  fee : Plane → ℝ → Ω → ℝ
  entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ
  int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ
  d : RangeData X P s H D S Y Z
  ax : ∀ l ∈ S, ‖a l‖ ≤ 1
  tiles : Tiles μ (s*P)
  parts : ∀ (w : Plane) (t : ℝ) o, Source X P s r D S Y Z b he
    (tiles.j o) t (freq w t) (twistL (sheetCol D F 224 w) X t) (twistR (rightTwist a (w 1)) t)
    (A t o) (fee w t o)
  hm : ∀ w t, AEStronglyMeasurable (fee w t) μ
  ht : ∀ w, AEStronglyMeasurable (fun t => ∫ o, fee w t o ∂μ) volume
  hw : AEStronglyMeasurable (fun w : Plane =>
    ∫ t : ℝ, ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, fee w t o ∂μ)) volume


variable {H : ℕ} {U L E : ℝ} {b : Budget H U L} {he : 0 ≤ E}
namespace Row
variable (a₀ : Row X P s r sgn D S F a φ Y Z b he μ)
def data : Expansion X P s r sgn D S F a φ 224 Y Z μ where
  cutoff := a₀.cutoff
  loc := a₀.loc
  A := a₀.A
  fee := a₀.fee
  entry := a₀.entry
  int := a₀.int
  domain := a₀.d.dom
  ax := a₀.ax
  sh := a₀.tiles.shells
  e := b.plan E he
  parts w t o := (a₀.parts w t o).build a₀.d w
  hm := a₀.hm
  ht := a₀.ht
  hw := a₀.hw

theorem price : a₀.data.coeff ≤ U^132*L^204*E :=
  b.coeff a₀.tiles a₀.d.size he
end Row

end Estimate
end MX19
