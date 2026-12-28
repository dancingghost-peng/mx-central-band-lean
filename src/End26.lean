import Raw26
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

namespace Spec
set_option maxRecDepth 14000 in
theorem fromBK {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hR : 0 ≤ R₀) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Library (s*P) ε K B W)
    (_raw : InverseBK a sgn cutoff)
    (_disc : ∀ t i, ∀ k ∈ (a.level i).d.f.I,
      Wave (slack ε H) (spread ε β H) (exceptional Y Z R₀) t i.1 (a.discTest cutoff sgn i t k))
    (_line : ∀ t u, Wave (slack ε H) (spread ε β H) (exceptional Y Z R₀) t (boxJ u)
      (transformE cutoff sgn t u)),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀) := by
  filter_upwards [uniform heps hb mother g K B W hk hw jp ig] with H h
  intro X P s r sgn D S Y Z R₀ φ v l cutoff hR ax hv loc hφ a raw disc cont
  exact h v l cutoff hR ax hv loc hφ (a.toAtlas cutoff sgn) raw.reverse ⟨disc,cont⟩

end Spec

end Estimate
end MX19
