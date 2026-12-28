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
variable {H : ℕ} {U L E : ℝ} {b : Budget H U L} {he : 0 ≤ E}
set_option maxRecDepth 12000 in
theorem at_seven (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (d : RangeData X P s H D S Y Z)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (tiles : Tiles μ (s*P)) {q : Test} (hp : motherFee q ≤ U)
    (hφ : ∃ c : ℝ, ∀ u, φ.f u = q.f (u+c))
    (pieces : ∀ t o, ∃ fee, Source X P s r D S Y Z b he (tiles.j o) t (freq 0 t)
      (twistL v X t) (twistR w t) (A t o) fee) :
    ‖seven (s*P) X sgn D S v w φ‖ ≤
      (U^134*L^204)*(target D X P r Y Z * E) := by
  have hj := b.up
  have hl := b.pos
  have h₀ := he
  apply (seven_eight (r:=r) v w cutoff d.dom hv hw loc A entry int tiles.shells (b.plan E he) ?_).trans
  · have hc := b.coeff tiles d.size he
    have ht : 0 ≤ target D X P r Y Z := by unfold target; positivity
    have hm := (mat_price hp hφ).2
    have hnn : 0 ≤ lineMass φ 224 := integral_nonneg fun _ => by positivity
    have h₂ : (2:ℝ) ≤ U := by linarith [b.sml.1]
    change tiles.shells.count*2*((b.plan E he).B*(b.plan E he).H)*
      (2*target D X P r Y Z)*2^224*lineMass φ 224 ≤ _
    rw [mul_assoc _ (2^224:ℝ)]
    apply le_trans (b:=U^132*L^204*E*(U*target D X P r Y Z)*U)
    · exact mul_le_mul (mul_le_mul hc (mul_le_mul_of_nonneg_right h₂ ht)
          (by positivity) (by positivity)) hm (mul_nonneg (by positivity) hnn) (by positivity)
    exact le_of_eq (by ring)
  intro t o
  obtain ⟨fee,h⟩ := pieces t o
  exact ⟨fee,h.build d 0⟩

end Estimate
end MX19
