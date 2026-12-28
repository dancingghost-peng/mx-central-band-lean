import Limit91
import Chart91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


theorem green (sf : Squarefree n) (p : Point) (d : Local n) :
    MX90.Green (ambient sf d) := by
  rintro f a c ⟨M,b⟩ x e
  rw [← full_eq sf p d c b a x e]
  refine ⟨_,limit_L2 sf p c b,fun j => ?_⟩
  obtain ⟨Q⟩ := boxing j
  exact ⟨_,chart p Q,cc p (limited j) c b,autom (cut j) f a,output_ae sf p c b (limited j),
    realizes p Q c⟩

theorem invariant (sf : Squarefree n) (p : Point) (d : Local n) : (ambient sf d).Stable :=
  MX90.stable (green sf p d)
end MX91
