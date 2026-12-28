import Reduce93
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

open ContinuousLinearMap
variable {C r : ℝ}
def constantFlow (D : Triple n →L[ℂ] H n) (b : ∀ x, ‖D x‖ ≤ C * ‖x‖) (r : ℝ) :
    Flow n C r := ⟨fun _ => D,fun _ => continuousOn_const,fun _ _ => b⟩
theorem line (D : Triple n →L[ℂ] H n) (b : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (r : ℝ) (p : Probe n) (A : H n) :
    (constantFlow D b r).Path p (fun t => A + t • D p.graph) := by
  intro t _
  simpa only [one_smul, constantFlow] using! (((hasDerivAt_id' t).smul_const (D p.graph)).const_add A)

theorem approx_cells (Y : ℝ) (hr : 0<r)
    (V : Submodule ℂ (H n)) [FiniteDimensional ℂ V]
    (t : ∀ x : H n, ∃ y ∈ V, ‖slice n ht_meas Y (resolvent43 (J n) x)-y‖ ≤ r^2 * ‖x‖) :
    Nonempty (Cells (n:=n) ht_meas Y 2 r) := by
  let S := slice n ht_meas Y
  let B := S - V.starProjection.comp S
  have nb : ‖B‖ ≤ 2 := by
    refine opNorm_le_bound B (by norm_num) fun x => ?_
    have i : ‖S x‖ ≤ ‖x‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [slice_ae x ht_meas Y] with z e
      change ‖cut43 x ht ht_meas Y z‖ ≤ _
      rw [e];by_cases h : ht z ≤ Y <;> simp [h]
    exact (norm_sub_le (S x) (V.starProjection (S x))).trans (by
      linarith [V.norm_starProjection_apply_le (S x)])
  have small : ‖B.comp (resolvent43 (J n))‖ ≤ 2*r^2 := by
    refine opNorm_le_bound _ (by positivity) fun x => ?_
    obtain ⟨y,h,e⟩ := t x
    let z := S (resolvent43 (J n) x)
    change ‖z - y‖ ≤ _ at e
    change ‖z-V.starProjection z‖ ≤ _
    have i := V.starProjection_eq_self_iff.mpr h
    have u := V.norm_starProjection_apply_le (z-y)
    rw [map_sub,i] at u
    rw [show z-V.starProjection z = z-y-(V.starProjection z-y) by abel]
    exact (norm_sub_le _ _).trans (by nlinarith)
  have b : ‖B.comp (J n)‖ ≤ 2*r := by
    have e := norm_adjoint_comp_self (adjoint (B.comp (J n)))
    rw [adjoint_adjoint,LinearIsometryEquiv.norm_map] at e
    have a : (B.comp (J n)).comp (adjoint (B.comp (J n))) =
        (B.comp (resolvent43 (J n))).comp (adjoint B) := by rw [adjoint_comp];rfl
    rw [a] at e
    have h := (opNorm_comp_le (B.comp (resolvent43 (J n))) (adjoint B)).trans
      (mul_le_mul small (show ‖adjoint B‖ ≤ 2 by simpa using nb) (norm_nonneg _) (by positivity))
    nlinarith
  let U := (graphSpace n).orthogonalProjectionOnto
  let D := (r⁻¹ : ℝ) • (B.comp (J n)).comp U
  have s (x) : ‖D x‖ ≤ 2 * ‖x‖ := by
    rw [show D x = r⁻¹ • B (J n (U x)) from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left ((B.comp (J n)).le_opNorm (U x)) (by positivity : 0≤r⁻¹)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul b ((graphSpace n).norm_orthogonalProjectionOnto_apply_le x)
      (norm_nonneg _) (by positivity)) (by positivity : 0≤r⁻¹)).trans
    exact le_of_eq (by field_simp)
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  refine ⟨⟨_,e.toContinuousLinearMap.comp (V.orthogonalProjectionOnto.comp S),
    V.subtypeL.comp e.symm.toContinuousLinearMap,constantFlow D s _,?_⟩⟩
  intro p
  refine ⟨_,line D s r p (V.starProjection (S p.value)),?_,?_⟩
  · rw [zero_smul,add_zero]
    change V.starProjection (S p.value) = (e.symm (e (V.orthogonalProjectionOnto (S p.value)))).val
    rw [e.symm_apply_apply]; rfl
  have u : U p.graph = test p := by
    change U (test p).val = _
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [show D p.graph = r⁻¹ • B (J n (U p.graph)) from rfl,u,test_value,
      smul_inv_smul₀ hr.ne']
  exact add_sub_cancel _ _
end MX93
