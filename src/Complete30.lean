import DSDer30
import Plus30
import ZeroMom30
import Uniform29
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
open Set

open scoped Topology
def plus_zero30 (a : ℝ) (ha : 7/32 < a) (hu : a < 1/2) :
    ClassicalKernel a (kernelSign 1) (mult 0) (waveKernel 1 0) (maassSymbol 1 0) := by
  have e : waveKernel 1 0 = fun y => -4 * dj 0 y := by
    funext y;rw [waveKernel,if_pos rfl,evenJ,if_pos rfl];rfl
  rw [e,show kernelSign 1 = 1 by norm_num [kernelSign],show mult 0 = 0 by norm_num [mult]]
  refine ⟨scaleR zero_radial30 _,?_,?_⟩
  · rw [dens_scale]
    exact (dj_mell (s:=(a:ℂ)) ha hu).1.const_mul _
  · intro s hs
    rw [mom_scale,zero_moment30 (by rwa [hs]) (by rwa [hs])]

/-- Constructed in the open strip, with the literal derivative at zero and
    the full closed exceptional strip. No automorphic input is used here. -/
def bk313_30 : BK313 where
  maass a ha hu sg hs v hv := by
    by_cases hsg : sg = 1
    · subst sg
      by_cases hn : v = 0
      · subst v; exact plus_zero30 a ha hu
      · exact plus_nz30 a ha hu v hv hn
    · have hm := hs.resolve_left hsg
      subst sg
      exact minus30 a ha v hv
  hol a ha hu k hk _ := hol30 a ha hu k hk

set_option maxRecDepth 14000 in
theorem complete_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach stirling29 contours29).lib sgn cutoff)
    (_grade : Graded (a.attach stirling29 contours29).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact uniform_eight heps mother g K W D₀ hk hw hD q₀ bk313_30


end Spec

end Estimate
end MX19
