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

def clip (j : ℕ) (d : ℝ) := if d ≤ j then min (profile d) (j:ℝ) else 0
theorem allow (j : ℕ) : Allowed (clip j) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_id measurable_const)
    (profile_meas.min measurable_const) measurable_const,fun x => ?_⟩
  unfold clip
  split <;> simp [profile_nonneg]
theorem clip_le (j : ℕ) (d : ℝ) : clip j d ≤ j := by unfold clip;split <;>simp
theorem rest (j : ℕ) : Allowed (fun d => profile d-clip j d) :=
  ⟨profile_meas.sub (allow j).1,fun d =>
    ⟨sub_nonneg.mpr ((allow j).2 d).2,sub_le_self _ ((allow j).2 d).1⟩⟩
theorem row_int {K : ℝ → ℝ} (t : Allowed K) (z : ℍ) :
    Integrable (fun w => K (dist z w)) := by
  refine (mass_int plane z).mono' (t.1.comp (measurable_const.dist measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (t.2 _).1]; exact (t.2 _).2

theorem thin {e : ℝ} (h : 0 < e) : ∃ j : ℕ, ∀ z : ℍ,
    (∫ w, profile (dist z w)-clip j (dist z w)) ≤ e := by
  let c := MX91.center
  have j : Tendsto (fun j => ∫ w : ℍ, profile (dist c w)-clip j (dist c w))
      atTop (𝓝 (∫ _ : ℍ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (kernel c)
    · exact fun i => (row_int (rest i) c).aestronglyMeasurable
    · exact MX91.mass_int plane c
    · intro i; filter_upwards with w
      rw [Real.norm_of_nonneg ((rest i).2 (dist c w)).1];exact ((rest i).2 _).2
    filter_upwards with w
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist c w)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (profile (dist c w)))] with i d b
    simp [clip,d,min_eq_left b]
  rw [integral_zero] at j
  obtain ⟨i,a⟩ := (j.eventually (gt_mem_nhds h)).exists
  refine ⟨i,fun z => ?_⟩
  have v (f : ℍ → ℝ) : (∫ w, f (affine z w)) = ∫ w, f w := by
    rw [frame]
    exact (measurePreserving_smul (mat z) (volume : Measure ℍ)).integral_comp
      (measurableEmbedding_const_smul (mat z)) f
  rw [←v]
  apply le_trans _ a.le
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with w
  have d : dist z (affine z w) = dist c w := by
    simpa only [affine_center] using (affine_iso z).dist_eq MX91.center w
  simp [d]

theorem clip_cont (j : ℕ) {x : ℝ} (e : 0<x) (u : x≠j) : ContinuousAt (clip j) x := by
  have a : ContinuousAt profile x := by
    have h : 0 < cosh x - 1 := sub_pos.mpr (one_lt_cosh.mpr e.ne')
    have q : ContinuousAt (k ∘ (fun t => cosh t - 1)) x :=
      ContinuousAt.comp (radial.diff _ h).continuousAt (by fun_prop)
    apply q.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with t ht
    simp [Function.comp,k,r37,arcosh_cosh ht.le]
  rcases lt_or_gt_of_ne u with v|v
  · apply ContinuousAt.congr_of_eventuallyEq (f:=fun t => min (profile t) (j:ℝ)) (a.min continuousAt_const)
    filter_upwards [gt_mem_nhds v] with y hy
    exact if_pos hy.le
  apply ContinuousAt.congr_of_eventuallyEq (f:=fun _ => (0:ℝ)) continuousAt_const
  filter_upwards [lt_mem_nhds v] with y hy
  exact if_neg hy.not_ge
end MX93
