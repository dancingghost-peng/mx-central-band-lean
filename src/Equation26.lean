import Errata26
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
theorem equation8 {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Literature (s*P) (ε/3) K B W)
    (_raw : Corrected a.lib sgn cutoff)
    (_disc : ∀ t i, ∀ k ∈ (a.lib.level i).d.f.I,
      Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t i.1 (a.lib.discTest cutoff sgn i t k))
    (_line : ∀ t u, Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t (boxJ u)
      (transformE cutoff sgn t u)),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  filter_upwards [paper19 heps mother g K B W hk hw jp ig] with H h
  intro X P s r sgn D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hφ a raw disc cont
  exact h v l cutoff hx hj hJ hr hR ax hv loc hφ a (raw.inverse ax.sf) disc cont

end Spec

end Estimate
end MX19
