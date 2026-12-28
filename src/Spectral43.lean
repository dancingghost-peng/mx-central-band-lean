import Operator43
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
variable {E V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every nonempty eigenspace has been included, so the orthogonal complement is zero. -/
theorem total43 {j : V →L[ℂ] E} (cp : IsCompactOperator (resolvent43 j))
    (ν : ℕ → ℝ) (covers : ∀ u : ℝ, eigenspace (resolvent43 j).toLinearMap (pole43 u) ≠ ⊥ →
      u ∈ Set.range ν) :
    (⨆ i, eigenspace (resolvent43 j).toLinearMap (pole43 (ν i))).topologicalClosure = ⊤ := by
  let T := (resolvent43 j).toLinearMap
  have b : (⨆ i, eigenspace T (pole43 (ν i))) = ⨆ a, eigenspace T a := by
    apply le_antisymm (iSup_le fun i => le_iSup (fun a => eigenspace T a) (pole43 (ν i)))
    apply iSup_le
    intro a
    by_cases z : eigenspace T a = ⊥
    · rw [z];exact bot_le
    obtain ⟨u,rfl⟩ := param43 (j:=j) (hasEigenvalue_iff.mpr z)
    obtain ⟨i,rfl⟩ := covers u z
    exact le_iSup (fun i => eigenspace T (pole43 (ν i))) i
  rw [Submodule.topologicalClosure_eq_top_iff,b]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot cp (symmetric43 j)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem finiteApprox43 [NormedSpace ℂ E] (P : ℕ → Submodule ℂ E)
    (dense : (⨆ i, P i).topologicalClosure = ⊤) (x : E) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset ℕ) (y : ∀ i, P i), ‖x - ∑ i ∈ t, (y i).val‖^2 < ε := by
  have mem : x ∈ closure ((⨆ i, P i : Submodule ℂ E) : Set E) := by
    change x ∈ (⨆ i, P i).topologicalClosure
    rw [dense];trivial
  obtain ⟨z,hz,h⟩ := Metric.mem_closure_iff.mp mem _ (Real.sqrt_pos.mpr he)
  obtain ⟨t,p⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz
  obtain ⟨y,rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum P z).mp p
  refine ⟨t,y,?_⟩
  rw [dist_eq_norm] at h
  nlinarith [Real.sq_sqrt he.le,norm_nonneg (x-∑ i ∈ t, (y i).val)]

/-- Padding with the natural numbers makes the construction independent
of whether infinitely many distinct spectral parameters have been supplied. -/
theorem number43 {S : Set ℝ} (c : S.Countable) :
    ∃ v : ℕ → ℝ, Function.Injective v ∧ S ⊆ Set.range v := by
  let U := S ∪ Set.range (fun i : ℕ => (i:ℝ))
  have a : U.Countable := c.union (Set.countable_range _)
  have b : U.Infinite :=
    (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono Set.subset_union_right
  have := a.to_subtype
  have := b.to_subtype
  let := Encodable.ofCountable U
  let := Denumerable.ofEncodableOfInfinite U
  let e := (Denumerable.eqv U).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro u hu
  obtain ⟨i,hi⟩ := e.surjective (⟨u,Or.inl hu⟩ : U)
  exact ⟨i,congrArg Subtype.val hi⟩

end Spec
end Estimate
end MX19
