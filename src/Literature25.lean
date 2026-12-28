import Leaf25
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

set_option maxRecDepth 10000 in
theorem literature_seven {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (q g : Test)
    (K B W : ℝ) (hw₀ : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop, 
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ}
      {φ : Test} (_hR : 0 ≤ R₀)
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
    (_pieces : ∀ t o, Leaf X P s r D S Y Z (H:=H)
      ε K B W g (spread ε β H) (exceptional Y Z R₀) (tiles.j o) t (freq 0 t)
      (twistL v X t) (twistR w t) (A t o)),

    ‖seven (s*P) X sgn D S v w φ‖ ≤
      (H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀) := by
  filter_upwards [prepare heps K B W g,uniform_seven heps hb q] with H h u
  obtain ⟨b,u⟩ := u
  intro Ω _ μ X P s r sgn D S Y Z R₀ φ hR v w cutoff d hv hw loc A entry int tiles hφ pieces
  have he : 0 ≤ exceptional Y Z R₀ := by
    have := d.dom.hy
    have := d.dom.hz
    unfold exceptional
    positivity
  exact u (he:=he) v w cutoff d hv hw loc A entry int tiles hφ
    (fun t o => (pieces t o).make jp ig hw₀ h b he d)

end Estimate
end MX19
