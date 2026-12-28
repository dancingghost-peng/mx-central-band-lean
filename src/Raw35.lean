import Shift35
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

structure Raw35 (S : Spectrum34 U) where
  ops : ∀ {n}, (sf : Squarefree n) → ∀ h i, (S.block n h i).Extra35 S.a sf
  initial : ∀ {n}, (sf : Squarefree n) → ∀ h i, (ops sf h i).Raw
  num : ∀ {n}, (sf : Squarefree n) → ∀ h i, (ops sf h i).Scalars

namespace Raw35
variable {S : Spectrum34 U} (D : Raw35 S)

def build : Refined35 S where
  ops := D.ops
  four sf h i := (D.ops sf h i).fromRaw (D.initial sf h i)
  num := D.num

theorem parity (sf : Squarefree n) {j : ℕ} (hj : keep32 D.build.seeds n false j)
    (u y : ℝ) (hy : 0 < y) :
    (D.build.seeds n false).F j (-u) y =
      (if (D.build.seeds n false).odd j then -1 else 1) * (D.build.seeds n false).F j u y := by
  obtain ⟨_,i,rfl⟩ := (show S.live n false j from hj.1)
  change (D.build.read n false (S.code i)).F (-u) y =
    (if (D.build.read n false (S.code i)).odd then -1 else 1) *
      (D.build.read n false (S.code i)).F u y
  rw [D.build.read_code sf]
  exact D.build.sign sf i rfl u y hy
end Raw35

set_option maxRecDepth 26000 in
theorem raw_eight35 {R : Ambient33}
    (a : Regular33 R) (V : Resolution34 (atLevel33 R))
    (T : Raw35 (V.spectrum a))
    (A : Literature32 T.build.seeds Ω33 (atLevel33 R)) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  exact refined_eight35 a V T.build A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
