import Reduction43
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
namespace Ambient43
variable {sf : Squarefree n} (A : Ambient43 sf)

/-- It suffices to preserve smooth or continuous test inputs. No spectral basis. -/
def Stable : Prop := ∀ x : sections43 n false 0,
    resolvent43 A.J (embed43 sf false 0 x) ∈ cuspK43 sf

theorem invariantK (st : A.Stable) {x : L43 n} (h : x ∈ cuspK43 sf) :
    resolvent43 A.J x ∈ cuspK43 sf := by
  have sub : (LinearMap.range (embed43 sf false 0) : Set (L43 n)) ⊆
      (resolvent43 A.J) ⁻¹' (cuspK43 sf : Set (L43 n)) := by
    rintro _ ⟨f,rfl⟩
    exact st f
  exact closure_minimal sub ((cuspClosed43 sf).preimage (resolvent43 A.J).continuous) h

theorem reduces (st : A.Stable) : A.Reduces := by
  intro v
  symm
  refine (cuspK43 sf).eq_starProjection_of_mem_of_inner_eq_zero
    (show A.J (A.V.starProjection v) ∈ cuspK43 sf from A.V.starProjection_apply_mem v) ?_
  intro w hw
  have b : adjoint A.J w ∈ A.V := A.invariantK st hw
  rw [← map_sub,← adjoint_inner_right]
  exact A.V.starProjection_inner_eq_zero v _ b

end Ambient43

end Spec
end Estimate
end MX19
