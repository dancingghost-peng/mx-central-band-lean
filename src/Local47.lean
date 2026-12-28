import Regular47
import Shift47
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
open scoped ComplexConjugate
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


/-- Normalized local polynomial data at the fixed finite places.
c is the shift of the symmetric square, twice the GL(d) shift. -/
def localNorm47 (c : ℂ) (χ : Char45 q) (z : ℂ) : Local46 → ℂ
  | .root p _ n eps => (eps * mon46 ((p:ℝ)^n) c) * χ (p:ZMod q)^n *
      mon46 ((p:ℝ)^n) (1/2-z)
  | .num p _ α => 1 - α * mon46 p c * χ (p:ZMod q) * mon46 p (-z)
  | .den p _ β _ => (1 - β * mon46 p (-c) * χ⁻¹ (p:ZMod q) * mon46 p (-(1-z)))⁻¹

theorem adjust47 (x : ℝ) (v w c z : ℂ) :
    v * mon46 x c * w * mon46 x z = v * w * mon46 x (c+z) := by
  rw [← monAdd47]
  ring

theorem localShift47 (c : ℂ) (χ : Char45 q) (s : ℂ) :
    localNorm47 c χ (s+c) = Local46.atS χ s := by
  funext j
  cases j <;> simp only [localNorm47,Local46.atS,adjust47] <;> ring_nf

def gamma47 (c : ℂ) (G : ℂ → ℂ) (J : List Local46) (δ : Fin m → ℂ)
    (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) (z : ℂ) :=
  G (z-c) * (J.map (localNorm47 c χ z)).prod *
    tate46 (fun j => δ j * mon46 q c) ψ χ z

theorem gammaShift47 (c : ℂ) (G : ℂ → ℂ) (J : List Local46) (δ : Fin m → ℂ)
    (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) (s : ℂ) :
    gamma47 c G J δ ψ χ (s+c) = G s * badAt47 J χ s * tate46 δ ψ χ s := by
  rw [gamma47,add_sub_cancel_right,auxShift47,localShift47,badAt47]

theorem continuity47 {c : ℂ} (hc : c.re = 0) (r : archReg46 G) (J : List Local46)
    (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    ContinuousAt (gamma47 c G J δ ψ χ) s := by
  have e : gamma47 c G J δ ψ χ = fun z =>
      G (z-c) * badAt47 J χ (z-c) * tate46 δ ψ χ (z-c) := by
    funext z
    simpa using gammaShift47 c G J δ ψ χ (z-c)
  rw [e]
  have l : (s-c).re < 0 := by simpa [hc]
  exact (gammaRegular47 r J δ ψ χ l).comp (f := fun z => z-c)
    (continuousAt_id.sub continuousAt_const)

end Spec
end Estimate
end MX19
