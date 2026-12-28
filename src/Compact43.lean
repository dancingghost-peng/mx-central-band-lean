import Data39
import Mathlib.Analysis.InnerProductSpace.Spectrum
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : E →L[ℂ] E}

omit [InnerProductSpace ℂ E] in
/-- Finite radius covers control every separated family, with no a priori enumeration. -/
theorem net43 {ι : Type} (f : ι → E) {K : Set E} (cp : IsCompact K)
    (inside : ∀ i, f i ∈ K) {r : ℝ} (pos : 0 < r)
    (sep : ∀ i j, i ≠ j → r ≤ dist (f i) (f j)) : Finite ι := by
  obtain ⟨s,fin,cov⟩ := Metric.totallyBounded_iff.mp cp.totallyBounded (r/2) (by positivity)
  have e (i) : ∃ x : s, dist (f i) x.val < r/2 := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp (cov (inside i))
    obtain ⟨v,w⟩ := mem_iUnion.mp hx
    exact ⟨⟨x,v⟩,w⟩
  choose g d using e
  let := fin.fintype
  apply Finite.of_injective g
  intro i j he
  by_contra hn
  have hi := d i
  rw [he] at hi
  have hj := d j
  rw [dist_comm] at hj
  linarith [sep i j hn,dist_triangle (f i) (g j).val (f j)]

theorem oneVector43 {a : ℂ} (ha : HasEigenvalue T.toLinearMap a) :
    ∃ x : eigenspace T.toLinearMap a, ‖x.val‖ = 1 := by
  obtain ⟨y,hy⟩ := ha.exists_hasEigenvector
  refine ⟨⟨(‖y‖:ℂ)⁻¹ • y,Submodule.smul_mem _ _ hy.1⟩,?_⟩
  simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy.2)

theorem compactCut43 (cp : IsCompactOperator T) (sym : T.IsSymmetric)
    {r : ℝ} (pos : 0 < r) :
    {a : ℂ | HasEigenvalue T.toLinearMap a ∧ r ≤ ‖a‖}.Finite := by
  let I := {a : ℂ // HasEigenvalue T.toLinearMap a ∧ r ≤ ‖a‖}
  choose x unit using fun i : I => oneVector43 (T:=T) i.property.1
  obtain ⟨K,k,inc⟩ := cp.image_closedBall_subset_compact 1
  let y : I → E := fun i => T (x i).val
  have w (i : I) : y i = i.val • (x i).val := mem_eigenspace_iff.mp (x i).property
  have u (i : I) : ‖y i‖ = ‖i.val‖ := by rw [w,norm_smul,unit,mul_one]
  change Finite I
  refine net43 y k (fun i => inc ⟨(x i).val,?_,rfl⟩) pos ?_
  · rw [Metric.mem_closedBall,dist_zero_right,unit]
  intro i j diff
  have z : ⟪(x i).val,(x j).val⟫ = 0 :=
    sym.orthogonalFamily_eigenspaces (fun he => diff (Subtype.ext he)) (x i) (x j)
  have t : ⟪y i,y j⟫ = 0 := by
    rw [w,w,inner_smul_left,inner_smul_right,z,mul_zero,mul_zero]
  have b := norm_sub_sq (𝕜:=ℂ) (y i) (y j)
  rw [t,map_zero,u,u] at b
  rw [dist_eq_norm]
  nlinarith [i.property.2,sq_nonneg ‖j.val‖,norm_nonneg (y i - y j)]

end Spec
end Estimate
end MX19
