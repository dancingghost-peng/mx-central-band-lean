import Forward42
import Reverse42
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
namespace References42
variable (R : References42) (A : Ready42 s)

include R A in
theorem literature :
    Literature32 s Ω33 U39 where
  dr _ := R.dr42 A
  positive _ := R.pos42 A
  inverse _ N sf sg hs := by
    exact back42 (R.base42 A) sf hs (fixedCols42 s N) (fixedLine42 N) ((R.onTable A).reverse N sf sg hs)
  weil := weil_transfer42 R.weil
  zeta := zeta_transfer42 R.zeta

include R A in
theorem budget {ε : ℝ} (he : 0 < ε) :
    ∃ K, (R.base42 A).originals.sources.Budget ε K :=
  (R.base42 A).originals.sources.uniform31 he

end References42

namespace Blocks37
variable {V : Resolution34 U39} (A : Blocks37 V)
include A in
theorem literature42 (D : Raw35 (V.spectrum regular38)) (R : References42) :
    Literature32 D.build.seeds Ω33 U39 :=
  R.literature (A.ready42 D)
end Blocks37
end Spec
end Estimate
end MX19
