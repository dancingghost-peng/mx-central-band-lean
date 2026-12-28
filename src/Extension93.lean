import Final92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem extend {G : Type} [AddCommGroup G] [Module ℂ G]
    (u : G →ₗ[ℂ] E) (v : G →ₗ[ℂ] K) {C : ℝ} (p : 0 ≤ C)
    (b : ∀ x, ‖v x‖ ≤ C * ‖u x‖) :
    ∃ D : E →L[ℂ] K, (∀ x, ‖D x‖ ≤ C*‖x‖) ∧ ∀ x, D (u x) = v x := by
  let V := (LinearMap.range u).topologicalClosure
  let : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let i : G →ₗ[ℂ] V := u.codRestrict V (fun x => Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self u x))
  have d : DenseRange i := by
    intro x
    rw [closure_subtype]
    change x.val ∈ closure _
    rw [←Set.range_comp]
    exact x.property
  refine ⟨(v.extendOfNorm i).comp V.orthogonalProjectionOnto,fun x => ?_,fun x => ?_⟩
  · exact (v.norm_extendOfNorm_apply_le d C b _).trans (mul_le_mul_of_nonneg_left
      (V.norm_orthogonalProjectionOnto_apply_le x) p)
  change v.extendOfNorm i (V.orthogonalProjectionOnto (i x).val) = v x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact v.extendOfNorm_eq d ⟨C,b⟩ x

theorem by_relation (R : E → K → Prop) (z : R 0 0)
    (a : ∀ {x y v w}, R x v → R y w → R (x+y) (v+w))
    (s : ∀ c : ℂ, ∀ {x v}, R x v → R (c • x) (c • v))
    {C : ℝ} (p : 0 ≤ C) (b : ∀ {x v}, R x v → ‖v‖ ≤ C * ‖x‖) :
    ∃ D : E →L[ℂ] K, (∀ x, ‖D x‖ ≤ C*‖x‖) ∧ ∀ x v, R x v → D x = v := by
  let S : Submodule ℂ (E × K) :=
    { carrier := {x | R x.1 x.2}
      zero_mem' := z
      add_mem' := fun h k => a h k
      smul_mem' := fun c _ h => s c h }
  obtain ⟨D,h,e⟩ := extend ((LinearMap.fst ℂ E K).comp S.subtype)
    ((LinearMap.snd ℂ E K).comp S.subtype) p (fun x => b x.property)
  exact ⟨D,h,fun x v k => e ⟨(x,v),k⟩⟩
end MX93
