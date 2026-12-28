import Root36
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
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

namespace Modes36
variable {V : Resolution34 (atLevel33 R)}
def chain (D : Modes36 V) (a : Regular33 R) (c : Reg36 R)
    (B : ∀ {n}, Squarefree n → ∀ h i, First36 ((V.spectrum a).block n h i))
    (H : ∀ {n} (sf : Squarefree n) (h : Bool) (i : ℕ), Piece34.Good36 (D.ops a c sf h i)) :
    Raw35 (V.spectrum a) where
  ops := D.ops a c
  initial sf h i := D.initial a c sf h i (B sf h i)
  num sf h i := Piece34.scalars36 a (P:=(V.spectrum a).block _ h i) (sf:=sf)
    (L:=fun j => (D.lift a c sf h i j).choose)
    (fun j => (D.lift a c sf h i j).choose_spec) (H sf h i)
end Modes36

set_option maxRecDepth 26000 in
theorem al_eight36 {R : Ambient33}
    (a : Regular33 R) (V : Resolution34 (atLevel33 R))
    (D₁ : Modes36 V) (c : Reg36 R)
    (B : ∀ {n}, Squarefree n → ∀ h i, First36 ((V.spectrum a).block n h i))
    (H₀ : ∀ {n} (sf : Squarefree n) (h : Bool) (i : ℕ), Piece34.Good36 (D₁.ops a c sf h i))
    (A : Literature32 (D₁.chain a c B H₀).build.seeds Ω33 (atLevel33 R)) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  exact raw_eight35 a V (D₁.chain a c B H₀) A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
