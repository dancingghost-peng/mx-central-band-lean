import Compare26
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
theorem paper19 {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
    (_raw : InverseBK a.lib sgn cutoff)
    (_disc : ∀ t i, ∀ k ∈ (a.lib.level i).d.f.I,
      Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t i.1 (a.lib.discTest cutoff sgn i t k))
    (_line : ∀ t u, Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t (boxJ u)
      (transformE cutoff sgn t u)),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  have he : 0 < ε/3 := by positivity
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eight he (le_refl 0) mother g K B W hk hw jp ig,
    ht.eventually (eventually_ge_atTop 2)] with H h hc
  intro X P s r sgn D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hφ a raw disc cont
  have h0 : 0 ≤ (K₀*P)^2/X := by positivity
  have h1 := h v l cutoff h0 ax hv loc hφ a raw disc cont
  rw [mul_zero,add_zero] at h1
  apply h1.trans
  apply (scale_printed D H X P r hx (by have := ax.large; omega) hj hJ hc
    ax.d.dom.hy ax.d.dom.hz hr h0 hR).trans
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ)),
    show ε/3*(↑(3:ℕ):ℝ) = ε by push_cast;ring]

end Spec

end Estimate
end MX19
