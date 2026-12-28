import Rank93
import Sample93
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

theorem atlas (sf : Squarefree n) : Atlas n ht_meas := by
  intro Y _
  refine ⟨2,by norm_num,fun r hr _ => ?_⟩
  let δ := r^2/2
  have p : 0<δ := by unfold δ;positivity
  obtain ⟨j,q⟩ := thin (sq_pos_of_pos p)
  obtain ⟨B,d,g⟩ := length_const sf
  obtain ⟨I,L,s⟩ := samples sf Y j (div_pos p d)
  let Q := (slice n ht_meas Y).comp (resolvent43 (J n))
  have z (x : H n) : ‖Q x‖ ≤ r^2*‖x‖+B*‖L x‖ := by
    refine closure_minimal (s:=(nice n:Set (H n))) (t:={v | ‖Q v‖ ≤ r^2*‖v‖+B*‖L v‖}) ?_
      (isClosed_le Q.continuous.norm (by fun_prop)) (dense_nice sf x)
    rintro u ⟨f,h,e⟩
    change ‖Q u‖ ≤ r^2*‖u‖+B*‖L u‖
    obtain ⟨M,m⟩ := h.bdd
    let v := output sf plane h.cont m (allow j)
    let A := slice n ht_meas Y
    have w : ‖A v‖ ≤ B*(δ/B*‖u‖+‖L u‖) := by
      apply g _ _ (by positivity)
      filter_upwards [slice_ae v ht_meas Y,output_ae sf plane h.cont m (allow j),
        ae_restrict_of_ae live_ae] with y hy a b
      change ‖cut43 v ht ht_meas Y y‖ ≤ _
      rw [hy]
      by_cases c : ht y ≤ Y
      · rw [indicator_of_mem (show y ∈ {y | ht y ≤ Y} from c)]
        change ‖v y‖ ≤ _
        change v y = _ at a
        rw [a]
        exact s u f h e y b c
      rw [indicator_of_notMem (show y ∉ {y | ht y ≤ Y} from c),norm_zero]
      positivity
    have l : ‖Q u-A v‖ ≤ δ*‖u‖ := by
      change ‖A (resolvent43 (J n) u)-A v‖ ≤ _
      rw [←map_sub]
      exact (contraction _ _).trans (schur sf h.cont m h.aut u e j p q)
    refine (norm_le_norm_sub_add _ (A v)).trans ((add_le_add l w).trans ?_)
    exact le_of_eq (by unfold δ;field_simp;ring)
  obtain ⟨V,m,h⟩ := rank L Q (sq_nonneg r) z
  exact approx_cells Y hr V h
end MX93
