import Approx33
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

theorem inputs33 {s : Seeds32} {U : CuspSpace32}
    (a : Cusp33 U) (b : Fresh33 s U) (c : Newforms33 s) :
    Inner32 s Ω33 ∧ Span32 s Ω33 U := by
  have t := fresh33 a.forms b
  exact ⟨inner33 a.forms t c,span33 a.forms t⟩

theorem joint33 {s : Seeds32} {U : CuspSpace32}
    (a : Cusp33 U) (b : Fresh33 s U) (c : Newforms33 s) :
    Certified32 s Ω33 U :=
  certify32 (inputs33 a b c).1 (inputs33 a b c).2

set_option maxRecDepth 26000 in
theorem domain_eight33 {seeds : Seeds32} {spaces : CuspSpace32}
    (a : Cusp33 spaces) (b : Fresh33 seeds spaces) (c : Newforms33 seeds)
    (A : Literature32 seeds Ω33 spaces) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact basis_eight32 (inputs33 a b c).1 (inputs33 a b c).2 A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
