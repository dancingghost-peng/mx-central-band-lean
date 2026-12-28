import Final93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}

open MX92
theorem smooth94 {u : ℂ → ℝ} (p : PDE37 l u) : Sm u := by
  intro x hx
  by_cases h : ∃ z : ℍ, u z ≠ 0
  · obtain ⟨z,h⟩ := h
    obtain ⟨b,C,d,r⟩ := fixed p h
    apply (show ContDiffAt ℝ ∞ (C⁻¹ • S b (onH37 u)) x from
      contDiffAt_const.smul (S_smooth b p.classical.cont.locallyIntegrable _ hx)).congr_of_eventuallyEq
    filter_upwards [hnhds hx] with w hw
    have e : S b (onH37 u) w = C*u w := r _ p ⟨w,hw⟩
    rw [Pi.smul_apply,smul_eq_mul,e,inv_mul_cancel_left₀ d]
  push Not at h
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [hnhds hx] with w hw
  exact h ⟨w,hw⟩

theorem pull_pde (a : G33) (P : ℂ → ℝ) (p : PDE37 l (coord37 f P)) :
    PDE37 l (coord37 (MX93.shift a f) P) := by
  have s := smooth94 p
  have j := MX93.moved_sm s a
  intro x hx
  refine ⟨(j _ hx).of_le (WithTop.coe_le_coe.mpr le_top),?_⟩
  let z : ℍ := ⟨x,hx⟩
  have e (w : ℍ) : coord37 (MX93.shift a f) P w = coord37 f P (MX93.act1 a • w : ℍ) :=
    (coord37val _ _ w).trans (coord37val f P (MX93.act1 a • w)).symm
  change laplace37 _ z = l * coord37 _ _ z
  rw [natural s j (MX93.act1 a) e z,e z]
  exact (p _ (UpperHalfPlane.im_pos _)).2

theorem pull_eigen (a : G33) (p : Eigen37 l f) : Eigen37 l (Slash33 false 0 a f) := by
  rw [show Slash33 false 0 a f = MX93.shift a f by funext z;simp [Slash33,phase33,MX93.shift]]
  exact ⟨pull_pde a _ p.1,pull_pde a _ p.2⟩
end MX94
