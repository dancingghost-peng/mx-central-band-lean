import Mathlib.NumberTheory.LSeries.Basic
import Twist46
import Local46
import Reflect46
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

def coeff46 (a : ℕ → ℂ) (χ : Char45 q) (n : ℕ) := χ (n:ZMod q) * a n

theorem standard46 (a : ℕ → ℂ) (χ : Char45 q) (s : ℂ) :
    LSeries (coeff46 a χ) s = series46 a χ s := by
  unfold LSeries series46
  refine tsum_congr fun i => ?_
  by_cases z : i = 0
  · simp [z,Lterm46,MulChar.map_zero]
  have h : 0 < (i:ℝ) := by positivity
  rw [LSeries.term_of_ne_zero z,coeff46,Lterm46,monCpow46 h,Complex.cpow_neg,div_eq_mul_inv]
  push_cast
  rfl

/-- Classical input in the normalization of the incomplete Dirichlet
series. The coefficient side fixes the continuation on an open half-plane.
There is no independent choice of a dual sequence or a dual L-function. -/
structure Unweighted46 (a : ℕ → ℂ) (J : List Local46) (G : ℂ → ℂ)
    (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) where
  L : ℂ → ℂ
  holo : Differentiable ℂ L
  finiteOrder : order46 L
  dirichlet : ∀ s : ℂ, 1 < s.re → L s = LSeries (coeff46 a χ) s
  functional : ∀ s : ℂ, s.re < 0 →
    L s = G s * (J.map (Local46.atS χ s)).prod * tate46 δ ψ χ s * conj (L (1-conj s))

def Unweighted46.equation (U : Unweighted46 a J G δ ψ χ) :
    Equation46 a (product46 J) G δ ψ χ where
  L := U.L
  holo := U.holo
  finiteOrder := U.finiteOrder
  dirichlet s h := (U.dirichlet s h).trans (standard46 _ _ _)
  fe := by
    intro s h
    rw [U.functional s h,U.dirichlet _ (by simp; linarith),standard46,dualStar46,productEq46,tateEq46]

theorem Unweighted46.unique (U V : Unweighted46 a J G δ ψ χ) : U.L = V.L := by
  have e : U.L =ᶠ[𝓝 (2:ℂ)] V.L := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with s hs
    exact (U.dirichlet s hs).trans (V.dirichlet s hs).symm
  exact (U.holo.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (V.holo.differentiableOn.analyticOnNhd isOpen_univ) e

structure Auxiliary46 (a : ℕ → ℂ) (m q : ℕ) [Fact q.Prime]
    (J : List Local46) (G : ℂ → ℂ) where
  psi : AddChar (ZMod q) ℂ
  nontrivial : psi ≠ 1
  kl : Deligne45 m psi
  euler : Euler45 a q m
  central : ‖∏ i, euler.z i‖ = 1
  twist : ∀ η : Char45 q, η.Even → η.IsPrimitive → (η^2).IsPrimitive → η ≠ η⁻¹ →
    Nonempty (Unweighted46 a J G euler.z psi (η^2))

def Auxiliary46.place (P : Auxiliary46 a m q J G) :
    Place46 a m q (product46 J) G where
  psi := P.psi
  nontrivial := P.nontrivial
  kl := P.kl
  euler := P.euler
  central := P.central
  identity η e p t n := (P.twist η e p t n).map Unweighted46.equation

end Spec
end Estimate
end MX19
