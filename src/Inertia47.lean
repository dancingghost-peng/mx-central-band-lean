import Source46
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


/-- Scalar inertia at the auxiliary place on the original rank d space.
The twist has character η⁻¹ in the Dirichlet series convention. -/
def shares47 (d : ℕ) (η : Char45 q) : Prop :=
  ∃ T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ), T ≠ 0 ∧
    ∀ (u : (ZMod q)ˣ) (v : Fin d → ℂ), T (η⁻¹ u • v) = η u • T v

theorem inertia47 (d : ℕ) (η : Char45 q) (h : (η^2).IsPrimitive) :
    ¬shares47 d η := by
  rintro ⟨T,t,r⟩
  obtain ⟨v,hv⟩ : ∃ v, T v ≠ 0 := by
    by_contra! e
    apply t
    exact LinearMap.ext (fun x => e x)
  apply distinct46 h
  apply DFunLike.ext
  intro x
  by_cases z : x = 0
  · simp [z,MulChar.map_zero]
  let u : (ZMod q)ˣ := Units.mk0 x z
  have e := r u v
  rw [map_smul] at e
  change η⁻¹ x • T v = η x • T v at e
  have y : (η⁻¹ x - η x) • T v = 0 := by rw [sub_smul,e,sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp y).resolve_right hv)).symm

end Spec
end Estimate
end MX19
