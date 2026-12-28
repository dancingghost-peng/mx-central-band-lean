import Radial92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


variable {a : ℍ → ℝ} {l : ℝ}

theorem kernel_symm (b : Bump) (z w : ℍ) : kernel b z w = kernel b w z := by
  rw [kernel_eq,kernel_eq,u37,u37,dist_comm]

theorem row (b : Bump) (z : ℍ) : onH37 (testK b z) = fun w : ℍ => kernel b z w := by
  funext w
  exact kernel_symm b w z

theorem test_smooth (b : Bump) (z : ℍ) : Sm (testK b z) :=
  fun _ h => (family b).left h z

theorem compact_row (b : Bump) (z : ℍ) : Compact (testK b z) := by
  apply (isCompact_closedBall z (rad b)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro w h
  rw [row] at h
  exact (kernel_ne b h).le

theorem row_cont (b : Bump) (z : ℍ) : Continuous (fun w : ℍ => kernel b z w) :=
  (family b).rt z.im_pos

theorem S_eq (b : Bump) (a : ℍ → ℝ) (z : ℍ) :
    S b a z = ∫ w : ℍ, kernel b z w * a w := by
  unfold S mix
  simp only [smul_eq_mul,mul_comm]

theorem S_orb (b : Bump) (h : Orb n a) : Orb n (onH37 (S b a)) := by
  intro g z
  obtain ⟨q,_,t⟩ := repr33 g
  have j : MeasurableEmbedding (fun w : ℍ => g • w) := by rw [funext t];exact emb33 q
  rw [onH37,onH37,S_eq,S_eq,←(mp_eff33 g).integral_comp j]
  simp [kernel_eq,u37,dd36,h _ _]

theorem S_smooth (b : Bump) (i : LocallyIntegrable a volume) : Sm (S b a) :=
  fun _ e => smooth_mix i (family b) e

theorem classical (b : Bump) (i : LocallyIntegrable a volume) (w : PlaneWeak a l) :
    PDE37 l (S b a) := by
  intro x hx
  let z : ℍ := ⟨x,hx⟩
  refine ⟨(S_smooth b i).lo _ hx,?_⟩
  change laplace37 (mix a (kernel b)) z = l*S b a z
  rw [lap_mix (family b) i (show H37 z from hx), S_eq]
  have t := w (testK b z) (test_smooth b z) (compact_row b z)
  have e (w : ℍ) : laplace37 (fun v => kernel b v w) z = laplace37 (testK b z) w := by
    change laplace37 (testK b w) z = _
    rw [k_lap,k_lap,u37,u37,dist_comm]
  simp_rw [e]
  rw [t]
  simp_rw [show ∀ w : ℍ, testK b z w = kernel b z w from fun w => kernel_symm b w z]
end MX92
