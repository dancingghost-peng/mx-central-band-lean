import Direct24
import SevenEight24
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
def exceptional (Y Z R₀ : ℝ) := 1+(R₀/(Z*Y))^(7/64:ℝ)

def fixed (Y Z H C R₀ : ℝ) (hy : 0 < Y) (hz : 0 < Z) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (hr : 0 ≤ R₀) : Schedule 224 :=
  orders H (C*exceptional Y Z R₀) hh (by unfold exceptional; positivity)

/-- R₀ = (K P)² / X, so R₀ / (Z Y) = ξ⁻². The free constants here
describe only the scalar test and raw column data. -/
theorem scaled_seven (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (dom : Domain X P s D S Y Z)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (sh : Shells μ) (C H R₀ : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 ≤ R₀)
    (pieces : ∀ t o, ∃ fee, Input X P s r D S Y Z ((fixed Y Z H C R₀ dom.hy dom.hz hH hC hR).raw 0 t (sh.j o))
      (fixed Y Z H C R₀ dom.hy dom.hz hH hC hR)
      (sh.j o) t (twistL v X t) (twistR w t) (A t o) fee) :
    ‖seven (s*P) X sgn D S v w φ‖ ≤
      (sh.count*4*(C*H)*2^224 * lineMass φ 224) *
        (target D X P r Y Z * exceptional Y Z R₀) := by
  apply (seven_eight v w cutoff dom hv hw loc A entry int sh
    (fixed Y Z H C R₀ dom.hy dom.hz hH hC hR) pieces).trans
  change sh.count*2*((C*exceptional Y Z R₀)*H)*(2*target D X P r Y Z)*2^224*lineMass φ 224 ≤ _
  exact le_of_eq (by ring)

namespace Expansion
variable (d : Expansion X P s r sgn D S F a φ m Y Z μ)
theorem fee_tail (w : Plane) (t : ℝ) (n : ℕ) :
    (∫ o in d.sh.tail n, d.fee w t o ∂μ) ≤ (1/2:ℝ)^n * (d.K*(freq w t)^m) := by
  let L := (d.e.B*d.e.H*eight D X P r Y Z)*(freq w t)^m
  have hl : 0 ≤ L := mul_nonneg (mul_nonneg (mul_nonneg d.e.hb d.e.hh) (eight_nn ..))
    (pow_nonneg (zero_le_one.trans (freq_ge w t)) _)
  have hi := (d.sh.pay n).1.integrable.mul_const L
  apply (integral_mono (d.payT w t).1.restrict hi (fun o => (d.priced w t o).2.2)).trans
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (d.sh.pay n).2 hl).trans
    (le_of_eq (by unfold L K coeff; ring))
end Expansion

end Estimate
end MX19
