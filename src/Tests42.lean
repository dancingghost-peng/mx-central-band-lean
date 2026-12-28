import Measure42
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
def Spectral42 (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h {z | |z.im| < 3/4} ∧
  (∀ z, h (-z) = h z) ∧ ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 2/3 →
    ‖h z‖ * (1+‖z‖)^3 ≤ C

theorem strip42 {h : ℂ → ℂ} (a : Adm31 h) : Spectral42 h := by
  obtain ⟨d,e,C,b⟩ := a
  refine ⟨d.differentiableOn,e,C,fun z hz => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by simp : (1:ℝ) ≤ 1+‖z‖) (by decide : 3 ≤ 102)) (norm_nonneg _)).trans
      (b z (by linarith))

def Geometric42 (H : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 3 H (Set.Ioi 0) ∧ ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Set.Ioi 0 ∧
    ∀ z : ℝ, 0 < z → z ∉ K → H z = 0

theorem compact42 (p : Test) (t : ∀ u, H₀ (Real.exp u) = p.f u) : Geometric42 H₀ := by
  have eq (z : ℝ) (v : 0 < z) : p.f (Real.log z) = H₀ z := by rw [← t,Real.exp_log v]
  refine ⟨?_,Real.exp '' tsupport p.f, p.cp.image Real.continuous_exp,?_,?_⟩
  · have u : ContDiffOn ℝ 3 Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono (fun z hz => (show 0 < z from hz).ne')
    have f : ContDiff ℝ 3 p.f := p.sm.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (f.comp_contDiffOn u).congr (fun z hz => (eq z hz).symm)
  · rintro _ ⟨z,_,rfl⟩
    exact Real.exp_pos z
  · intro z hz ng
    by_contra he
    apply ng
    exact ⟨Real.log z,subset_tsupport p.f (show p.f (Real.log z) ≠ 0 by rw [eq z hz];exact he),
      Real.exp_log hz⟩
end Spec
end Estimate
end MX19
