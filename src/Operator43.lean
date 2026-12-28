import Compact43
import Mathlib.Analysis.InnerProductSpace.Adjoint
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
open ContinuousLinearMap

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Form norm squared = mass plus Dirichlet energy. -/
def resolvent43 (j : V →L[ℂ] E) := j.comp (adjoint j)

def weak43 (j : V →L[ℂ] E) (u : V) (l₀ : ℝ) : Prop :=
  ∀ w : V, ⟪w,u⟫ = ((1+l₀ : ℝ):ℂ) * ⟪j w,j u⟫

def pole43 (ν : ℝ) : ℂ := ((5/4+ν:ℝ):ℂ)⁻¹

theorem poleInj43 : Function.Injective pole43 := by
  intro x y e
  exact add_left_cancel (Complex.ofReal_injective (inv_injective e :
    ((5/4+x:ℝ):ℂ) = ((5/4+y:ℝ):ℂ)))

variable {j : V →L[ℂ] E}
theorem compactResolvent43 (cp : IsCompactOperator j) :
    IsCompactOperator (resolvent43 j) := cp.comp_clm _

theorem symmetric43 (j : V →L[ℂ] E) : (resolvent43 j).IsSymmetric := by
  intro x y
  change ⟪j (adjoint j x), y⟫ = ⟪x,j (adjoint j y)⟫
  rw [← adjoint_inner_right,← adjoint_inner_left j (adjoint j y) x]

theorem trivialKernel43 (dense : DenseRange j) {x : E} (hx : resolvent43 j x = 0) :
    x = 0 := by
  have h : adjoint j x = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [adjoint_inner_left,show j (adjoint j x) = 0 from hx,inner_zero_right]
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  refine dense.induction_on (p:=fun z => ⟪z,x⟫ = 0) x
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro v
  rw [← adjoint_inner_right,h,inner_zero_right]

theorem noZero43 (dense : DenseRange j) {a : ℂ}
    (u : HasEigenvalue (resolvent43 j).toLinearMap a) : a ≠ 0 := by
  obtain ⟨v,hv⟩ := u.exists_hasEigenvector
  rintro rfl
  exact hv.2 (trivialKernel43 dense (hv.apply_eq_smul.trans (zero_smul _ _)))

theorem param43 {a : ℂ}
    (u : HasEigenvalue (resolvent43 j).toLinearMap a) : ∃ ν : ℝ, a = pole43 ν := by
  have h : (a.re:ℂ) = a :=
    Complex.conj_eq_iff_re.mp ((symmetric43 j).conj_eigenvalue_eq_self u)
  refine ⟨a.re⁻¹-5/4,?_⟩
  rw [pole43,show (5/4:ℝ)+(a.re⁻¹-5/4) = a.re⁻¹ by ring,Complex.ofReal_inv,inv_inv,h]

theorem toWeak43 (dense : DenseRange j) {x : E} {ν : ℝ}
    (u : HasEigenvector (resolvent43 j).toLinearMap (pole43 ν) x) :
    ∃ y : V, j y = x ∧ weak43 j y (1/4+ν) := by
  let c : ℂ := ((5/4+ν:ℝ):ℂ)
  have nc : c ≠ 0 := by
    intro z
    have v : HasEigenvalue (resolvent43 j).toLinearMap (pole43 ν) :=
      hasEigenvalue_iff.mpr (by
        intro b
        have mem : x ∈ eigenspace (resolvent43 j).toLinearMap (pole43 ν) := u.1
        rw [b] at mem
        exact u.2 (by simpa using mem))
    exact noZero43 dense v (show c⁻¹ = 0 by rw [z,inv_zero])
  have b : j (c • adjoint j x) = x := by
    rw [map_smul,show j (adjoint j x) = c⁻¹ • x from u.apply_eq_smul,
      smul_smul,mul_inv_cancel₀ nc,one_smul]
  refine ⟨_,b,fun w => ?_⟩
  rw [b,inner_smul_right,adjoint_inner_right,show (1:ℝ)+(1/4+ν)=5/4+ν by ring]

end Spec
end Estimate
end MX19
