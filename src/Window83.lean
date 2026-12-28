import Volume83
import Pick83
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

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

open MX55 (size)
open MX48 (slope)

theorem failed_band (B : ℝ) (sw : SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → d ∈ bands (moduli H X B) →
    3*MX76.quota H B <
      ∑ q∈band (moduli H X B) d, |MX72.signed H X t q (MX78.outside H)| →
    ∃ e ∈ MX78.stayed H t, ∃ σ : Perm, ∃ y : Four, ∃ r : Bool,
      let e₁ := oriented e σ
      Setup H t B e₁ y ∧
      Lengths H e₁ r d (slope y y.u) (slope y y.j+slope y y.k) (slope y y.v) ∧
      ((H:ℝ)/logScale H^20 < 16 * (size3 e₁ r:ℝ) ∧ size3 e₁ r ≤ H) ∧
      (∀ q, MX72.unitSum H X t q e = halfCell H X t q e₁ true + halfCell H X t q e₁ false) ∧
      size H 11 / 2 < ∑ q∈band (moduli H X B) d, |halfCell H X t q e₁ r| := by
  filter_upwards [pick83 B sw abl,MX49.small B] with H h hs
  intro X t d hx hu ht hd ha
  have hq : band (moduli H X B) d ⊆ moduli H X B := filter_subset _ _
  obtain ⟨e,he,σ,y,r,hy,heq,hh⟩ := h hx hu hq ht ha
  exact ⟨e,he,σ,y,r,hy,lengths83 hs hy ht hd r,volume83 hy ht r,
    fun q => (heq q).trans (halves ..),hh⟩

end MX83

