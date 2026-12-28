import Arch46
import Finite46
import Order46
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
variable [Fact q.Prime]

/-- The local factor at q is given as a product of m GL(1) factors.
The product of the unramified parameters may have a nontrivial phase. -/
def atQ46 (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) (s : ℂ) :=
  ∏ i, δ i * mon46 q (-s) * gaussSum χ ψ

theorem ramified46 (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) (s : ℂ) :
    atQ46 δ ψ χ s = (∏ i, δ i) * mon46 ((q:ℝ)^m) (-s) * gaussSum χ ψ ^ m := by
  simp [atQ46,Finset.prod_mul_distrib,monPow46]

def dual46 (a : ℕ → ℂ) (χ : Char45 q) (s : ℂ) :=
  series46 (fun b => star (a b)) (χ⁻¹) (1-s)

/-- Specialization of the incomplete, unweighted functional equation to
the half-plane where the dual Dirichlet series converges. No test or scale. -/
structure Equation46 (a : ℕ → ℂ) (D : Bad46) (G : ℂ → ℂ)
    (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) where
  L : ℂ → ℂ
  holo : Differentiable ℂ L
  finiteOrder : order46 L
  dirichlet : ∀ s : ℂ, 1 < s.re → L s = series46 a χ s
  fe : ∀ s : ℂ, s.re < 0 →
    L s = G s * D.value χ s * atQ46 δ ψ χ s * dual46 a χ s

theorem dualAbs46 (u : absolute44 a) (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    Summable (fun b => ‖Lterm46 (fun j => star (a j)) χ⁻¹ (1-s) b‖) := by
  have v : absolute44 (fun j => star (a j)) := by
    simpa [absolute44] using u
  exact Labs46 v _ (by simp; linarith)

end Spec
end Estimate
end MX19
