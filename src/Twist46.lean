import Growth46
import Right46
import Boundary46
import Support46
import Source45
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
variable [Fact q.Prime] {D : Bad46} {G : ℂ → ℂ}
   {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}

/-- The only global twisted input. No w, N, contour, dual kernel or averaging. -/
def BB46 (a : ℕ → ℂ) (D : Bad46) (G : ℂ → ℂ)
    (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) :=
  ∀ η : Char45 q, η.Even → η.IsPrimitive → (η^2).IsPrimitive → η ≠ η⁻¹ →
    Nonempty (Equation46 a D G δ ψ (η^2))

theorem twisted46 (u : absolute44 a) (W : Window46 w) (r : archReg46 G)
    (h : BB46 a D G δ ψ) :
    TwistedFE45 a w m D.expand ((arch46 W r).rotate (∏ i, δ i)) ψ := by
  intro η even prim sq N hn _
  obtain ⟨E⟩ := h η even prim sq (distinct46 sq)
  exact ⟨edge46 w E.L N 2,strip46 W (E.strip r u) _,
    rightEdge46 W _ u hn E.dirichlet,E.leftEdge W r u hn⟩

/-- The same unramified roots enter both Euler-factor deletion and the
local product of GL(1) constants in the functional equation. -/
structure Place46 (a : ℕ → ℂ) (m q : ℕ) [Fact q.Prime]
    (D : Bad46) (G : ℂ → ℂ) where
  psi : AddChar (ZMod q) ℂ
  nontrivial : psi ≠ 1
  kl : Deligne45 m psi
  euler : Euler45 a q m
  central : ‖∏ i, euler.z i‖ = 1
  identity : BB46 a D G euler.z psi

def Place46.previous (P : Place46 a m q D G)
    (u : absolute44 a) (W : Window46 w) (r : archReg46 G) :
    GoodPlace45 a w m q D.expand (arch46 W r) :=
  ⟨_,P.central,P.psi,P.nontrivial,P.kl,P.euler,twisted46 u W r P.identity⟩

end Spec
end Estimate
end MX19
