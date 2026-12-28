import Order46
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


/-- An eventual bound, as obtained from the finite order of an entire function. -/
def finite47 (F : ℂ → ℂ) : Prop :=
  ∃ (k : ℕ) (C R : ℝ), 0 < C ∧ ∀ z : ℂ, R ≤ ‖z‖ →
    ‖F z‖ ≤ C * Real.exp (C * (1+‖z‖)^k)

def reg47 (s : ℂ) : ℂ := s * (1-s)

theorem regAway47 (s : ℂ) (h : 2 ≤ ‖s‖) : 1 ≤ ‖reg47 s‖ := by
  have a := norm_sub_norm_le s (1:ℂ)
  rw [norm_sub_rev, norm_one] at a
  rw [reg47,norm_mul]
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem remove47 {F L : ℂ → ℂ} (h : finite47 F) (e : ∀ z, F z = reg47 z * L z) :
    finite47 L := by
  obtain ⟨k,C,R,hc,t⟩ := h
  refine ⟨k,C,max R 2,hc,fun z hz => ?_⟩
  apply le_trans _ (t z (le_trans (le_max_left _ _) hz))
  rw [e,norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (regAway47 _ ((le_max_right _ _).trans hz))

theorem translate47 {L : ℂ → ℂ} (h : finite47 L) (c : ℂ) :
    finite47 (fun s => L (s+c)) := by
  obtain ⟨k,C,R,hc,t⟩ := h
  have hc' : C ≤ C*(1+‖c‖)^k :=
    le_mul_of_one_le_right hc.le (one_le_pow₀ (by simp))
  refine ⟨k,C*(1+‖c‖)^k,R+‖c‖,hc.trans_le hc',fun s hs => ?_⟩
  have a := norm_sub_norm_le s (-c)
  rw [norm_neg,sub_neg_eq_add] at a
  apply le_trans (t _ (show R ≤ ‖s+c‖ by linarith))
  refine mul_le_mul hc' (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [norm_add_le s c, mul_nonneg (norm_nonneg c) (norm_nonneg s)]

theorem complete47 {L : ℂ → ℂ} (h : finite47 L) (d : Continuous L) : order46 L := by
  obtain ⟨k,C,R,hc,t⟩ := h
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn d.continuousOn
  have u : 0 < max C B := hc.trans_le (le_max_left _ _)
  refine ⟨k,max C B,u,fun z _ => ?_⟩
  rcases le_total R ‖z‖ with a|a
  · refine le_trans (t z a) (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (by positivity) u.le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have e : ‖L z‖ ≤ max C B :=
      (b z (by simpa [Metric.mem_closedBall] using a)).trans (le_max_right _ _)
    exact e.trans (le_mul_of_one_le_right u.le (Real.one_le_exp (by positivity)))

end Spec
end Estimate
end MX19
