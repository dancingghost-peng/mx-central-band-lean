import Rows93
import Bounded93
import Schur93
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

theorem one_row (sf : Squarefree n) (j : ℕ) (v : ℍ) :
    ∃ R : H n →L[ℂ] ℂ, ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
      ∀ x : H n, (x : ℍ → ℂ) =ᵐ[area43 n] f → R x = conv (clip j) f v := by
  apply pairing sf (isCompact_closedBall v (j:ℝ))
    (k:=fun w => (clip j (dist v w):ℂ))
  · exact Complex.measurable_ofReal.comp ((allow j).1.comp (measurable_const.dist measurable_id))
  · intro w hw
    rw [Metric.mem_closedBall,dist_comm] at hw
    simp [clip,hw]
  · refine ⟨j,fun w => ?_⟩
    rw [Complex.norm_real,Real.norm_of_nonneg ((allow j).2 _).1]
    exact clip_le _ _

theorem samples (sf : Squarefree n) (Y : ℝ) (j : ℕ) {ε : ℝ} (p : 0<ε) :
    ∃ (I : Finset ℍ) (L : H n →L[ℂ] (I → ℂ)), ∀ x : H n, ∀ f : ℍ → ℂ, BC n f →
    (x : ℍ → ℂ) =ᵐ[area43 n] f → ∀ z, live z → ht z ≤ Y →
      ‖conv (clip j) f z‖ ≤ ε*‖x‖+‖L x‖ := by
  obtain ⟨K,h,t⟩ := compact_cap sf Y
  obtain ⟨I,b⟩ := variation sf h j p
  choose R r using one_row sf j
  let L : H n →L[ℂ] (I → ℂ) := ContinuousLinearMap.pi (fun i : I => R i.val)
  refine ⟨I,L,fun x f c e z v w => ?_⟩
  obtain ⟨g,hg,hz⟩ := t z v w
  obtain ⟨y,hy,q⟩ := b _ hz
  have a := q f c.aut c.cont x e
  rw [(stable36 (autom _ _ c.aut)) g hg] at a
  have u : ‖conv (clip j) f y‖ ≤ ‖L x‖ := by
    rw [←r y f c.aut c.cont x e]
    exact norm_le_pi_norm (L x) (⟨y,hy⟩ : I)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add a u)

theorem contraction (Y : ℝ) (x : H n) : ‖slice n ht_meas Y x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [slice_ae x ht_meas Y] with z e
  change ‖cut43 x ht ht_meas Y z‖ ≤ _
  rw [e]; by_cases h : ht z ≤ Y <;> simp [h]
end MX93
