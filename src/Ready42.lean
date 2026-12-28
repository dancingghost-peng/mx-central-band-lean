import OldModes42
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
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
structure Ready42 (s : Seeds32) : Prop where
  basis : Certified32 s Ω33 U39
  cusp : ∀ {N}, Squarefree N → ∀ i, s.live32 N false i →
    let B := s.basis32 N false
    Sign42 (B.F i) (B.odd i) ∧ Eigen37 (1/4 + B.ν i) (pull33 (B.F i))

namespace Blocks37
variable {V : Resolution34 U39} (A : Blocks37 V)
include A in
theorem tags42 (D : Raw35 (V.spectrum regular38)) : Tags42 D.build.seeds := by
  intro q sf j hj
  refine ⟨D.parity sf hj,?_⟩
  let S := V.spectrum regular38
  obtain ⟨_,i,rfl⟩ := (show S.live q false j from hj.1)
  change Eigen37 (1/4 + (D.build.read q false (S.code i)).ν)
    (pull33 (D.build.read q false (S.code i)).F)
  rw [D.build.read_code sf]
  have ne : (V.block q false i.fst).d ≠ 0 := S.size sf i
  exact A.laplace sf i.fst ne (D.build.vec sf i).val

include A in
theorem ready42 (D : Raw35 (V.spectrum regular38)) : Ready42 D.build.seeds :=
  ⟨D.build.certified,fun sf _ hi => Tags42.all (A.tags42 D) sf hi⟩
end Blocks37
end Spec
end Estimate
end MX19
