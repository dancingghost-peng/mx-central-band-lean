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
variable {V E Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MetricSpace Z]

/-- Local Rellich and the cusp tail are measured in the ambient metric.
No projection of a truncated function to the cusp space is required. -/
structure Ends43 (j : V →L[ℂ] E) (ι : E → Z) : Prop where
  iso : Isometry ι
  exhaust : ∃ B : ℝ, 0 < B ∧ ∀ Y : ℝ, 1 ≤ Y →
    ∃ cut : V → Z, TotallyBounded (cut '' Metric.closedBall 0 1) ∧
      ∀ x ∈ Metric.closedBall (0:V) 1, (Y * dist (ι (j x)) (cut x))^2 ≤ B^2

theorem Ends43.compact {j : V →L[ℂ] E} {ι : E → Z} (d : Ends43 j ι) :
    IsCompactOperator j := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact j.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  refine ⟨closure (j '' Metric.closedBall 0 1),?_,subset_closure⟩
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε he
  obtain ⟨B,b,h⟩ := d.exhaust
  let Y := 1 + 4*B/ε
  have hy : 1 ≤ Y := by unfold Y;exact le_add_of_nonneg_right (by positivity)
  have yp : 0 < Y := by linarith
  obtain ⟨f,t,e⟩ := h Y hy
  have a (x) (hx : x ∈ Metric.closedBall (0:V) 1) :
      dist (ι (j x)) (f x) < ε/4 := by
    have q : Y * dist (ι (j x)) (f x) ≤ B := by nlinarith [e x hx]
    apply (mul_lt_mul_iff_right₀ yp).mp
    exact lt_of_le_of_lt q (by unfold Y;field_simp;linarith)
  obtain ⟨s,sub,fin,cov⟩ := Metric.finite_approx_of_totallyBounded t (ε/2) (by positivity)
  choose g hg val using fun z : s => sub z.property
  let := fin.fintype
  refine ⟨Set.range (fun z : s => j (g z)),Set.finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,u⟩ := mem_iUnion.mp (cov (mem_image_of_mem f hx))
  obtain ⟨v,w⟩ := mem_iUnion.mp u
  let r : s := ⟨z,v⟩
  refine mem_iUnion.mpr ⟨j (g r),mem_iUnion.mpr ⟨⟨r,rfl⟩,?_⟩⟩
  have l : dist (f x) (f (g r)) < ε/2 := by rw [val];exact w
  rw [Metric.mem_ball,← d.iso.dist_eq]
  have b' := a _ (hg r)
  rw [dist_comm] at b'
  linarith [a x hx,dist_triangle (ι (j x)) (f x) (ι (j (g r))),
    dist_triangle (f x) (f (g r)) (ι (j (g r)))]

end Spec
end Estimate
end MX19
