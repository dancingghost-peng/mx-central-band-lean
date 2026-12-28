import Growth25
import Direct25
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


/- The threshold precedes the choice of the entire window. β=0
is the original regime. E is the exceptional spectral factor. -/
set_option maxRecDepth 10000 in
theorem uniform_seven {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (q : Test) :
    ∀ᶠ H : ℕ in atTop, ∃ b : Budget H (slack ε H) (spread ε β H),
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ}
      {φ : Test} {he : 0 ≤ exceptional Y Z R₀}
      (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (_d : RangeData X P s H D S Y Z)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (_hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (_entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (_int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (tiles : Tiles μ (s*P)) 
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = q.f (u+c))
    (_pieces : ∀ t o, ∃ fee, Source X P s r D S Y Z b he (tiles.j o) t (freq 0 t)
      (twistL v X t) (twistR w t) (A t o) fee) ,

    ‖seven (s*P) X sgn D S v w φ‖ ≤
      (H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀) := by
  filter_upwards [ready heps hb (motherFee q)] with H h
  obtain ⟨hH,hq,b⟩ := h
  refine ⟨b,?_⟩
  intro Ω _ μ X P s r sgn D S Y Z R₀ φ he v w cutoff d hv hw loc A entry int tiles hφ pieces
  have h₀ := he
  apply (at_seven v w cutoff d hv hw loc A entry int tiles hq hφ pieces).trans
  exact mul_le_mul_of_nonneg_right (absorb heps hH (by decide)) (by unfold target; positivity)

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] 
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : ℕ} {U L E Q : ℝ} {b : Budget H U L} {he : 0 ≤ E}
variable {c : Strip23} {f : Profile I} {q : Test}

theorem uniform_window {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (f : Profile I) (q : Test) :
    ∀ᶠ H : ℕ in atTop, ∃ b : Budget H (slack ε H) (spread ε β H),
    f.cost ≤ slack ε H ∧ motherFee q ≤ slack ε H ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {c : Strip23} {Q E : ℝ} {he : 0 ≤ E} (w : Window c f q b he Q μ),
      AEStronglyMeasurable w.data.spectra.price volume →
      ‖c.block‖ ≤ (H:ℝ)^(ε+(431:ℕ)*β)*w.main := by
  filter_upwards [ready heps hb (max f.cost (motherFee q))] with H h
  obtain ⟨hH,hq,b⟩ := h
  refine ⟨b,(max_le_iff.mp hq).1,(max_le_iff.mp hq).2,?_⟩
  intro Ω _ μ c Q E he w hm
  exact (w.charged hm).trans (mul_le_mul_of_nonneg_right
    (absorb heps hH (by decide)) w.main_nn)

end Estimate
end MX19
