import Bridge93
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

theorem rank {I : Type} [Fintype I] (L : H n →L[ℂ] (I → ℂ)) (Q : H n →L[ℂ] H n)
    {D δ : ℝ} (p : 0≤δ) (h : ∀ x, ‖Q x‖ ≤ δ*‖x‖+D*‖L x‖) :
    ∃ V : Submodule ℂ (H n), FiniteDimensional ℂ V ∧
      ∀ x, ∃ y ∈ V, ‖Q x-y‖ ≤ δ*‖x‖ := by
  let K := L.ker
  let : CompleteSpace K := L.isClosed_ker.completeSpace_coe
  let T := L.toLinearMap.comp Kᗮ.subtype
  have i : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have k : x.val ∈ K := hx
    exact Subtype.ext (inner_self_eq_zero.mp (x.property x.val k))
  let := FiniteDimensional.of_injective T i
  refine ⟨Kᗮ.map Q.toLinearMap,by infer_instance, fun x => ?_⟩
  refine ⟨Q (x-K.starProjection x),⟨_,K.sub_starProjection_mem_orthogonal x,rfl⟩,?_⟩
  rw [map_sub,sub_sub_cancel]
  have e : L (K.starProjection x) = 0 := K.starProjection_apply_mem x
  have a := h (K.starProjection x)
  rw [e,norm_zero,mul_zero,add_zero] at a
  exact a.trans (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) p)

theorem length_const (sf : Squarefree n) : ∃ B : ℝ, 0 < B ∧ ∀ x : H n, ∀ M : ℝ, 0≤M →
    (∀ᵐ z ∂area43 n, ‖x z‖ ≤ M) → ‖x‖ ≤ B*M := by
  let := finite sf
  let v := (memLp_const (1:ℂ) (μ:=area43 n) (p:=2)).toLp _
  refine ⟨‖v‖+1,by positivity,fun x M h b => ?_⟩
  have m : ‖x‖ ≤ ‖(M:ℂ) • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [b,Lp.coeFn_smul (M:ℂ) v,(memLp_const (1:ℂ) (μ:=area43 n) (p:=2)).coeFn_toLp] with z e a q
    change v z = 1 at q
    rw [a,Pi.smul_apply,q]
    simpa [Complex.norm_real,Real.norm_of_nonneg h] using e
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h] at m
  nlinarith
end MX93
