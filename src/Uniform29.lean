import Cost29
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

variable {P r level : ℕ} {T Y Z V : ℝ} {I D S : Finset ℕ} {p : Test}
  {w ν : ℕ → ℝ} {eig : ℕ → ℕ → ℝ}


theorem moment29 (b : MX18.Box level P r Y Z D S p)
    (ht : 1 ≤ T)
    (tr : FullTrace level (logKernel T) I (tracedWeight w ν T) eig (diagonalT T))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hν : ∀ i ∈ I, -(7/64)^2 ≤ ν i ∧ ν i ≤ T^2)
    (a : ℤ) (v : ℕ → ℂ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V) :
    MX18.moment I D S w eig v p Y r a ≤
      (diagonalT T * (b.W * ((D.card:ℝ)*S.card*V^2)) +
       (D.card:ℝ)^2 * ((32*((b.L:ℝ)+1)*b.U*tauMax b.N*testCost p p.dual (fund29*T^184))/P *
         (Y^2 + 4*r*Z*Y))) / floorT := by
  exact MX18.moment18 b ht (kernel_smooth ht) (mellin29 ht) tr hw hν a v hv hV

set_option maxRecDepth 14000 in
theorem uniform_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (sp : BK313) :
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
  exact series_eight heps mother g K G29 W D₀ hk hw hD q₀ gamma_strip29 sp

end Spec

end Estimate
end MX19
