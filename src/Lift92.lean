import Local92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {p a : ℍ → ℝ}
theorem fold_val (sf : Squarefree n) (f : ℍ → ℝ) {z : ℍ} (h : z ∈ region33 n) :
    fold n ((region33 n).indicator f) z = f z := by
  rw [fold,tsum_eq_single 1,one_smul,indicator_of_mem h]
  intro g hg
  exact indicator_of_notMem (fun v => hg (orbit_zero sf h g v)) _

theorem measurable_fold (n : ℕ) (j : Measurable a) : Measurable (fold n a) :=
  Measurable.tsum fun g => j.comp (measurable_const_smul g)

theorem loc (sf : Squarefree n) (a1 : Orb n a) (am : Measurable a)
    (ai : Integrable a (area43 n)) : LocallyIntegrable a volume := by
  apply locallyIntegrable_iff.mpr
  intro K h
  refine ⟨am.aestronglyMeasurable,?_⟩
  obtain ⟨T,c⟩ := tiles n h
  rw [hasFiniteIntegral_iff_enorm,←lintegral_indicator h.measurableSet,
    (actual33 sf).domain.lintegral_eq_tsum'',← lintegral_tsum]
  · apply lt_of_le_of_lt _ (show (T.card:ℝ≥0∞)*(∫⁻ z, ‖a z‖ₑ ∂area43 n) < ⊤ from
      ENNReal.mul_lt_top (by simp) ai.hasFiniteIntegral)
    rw [←lintegral_const_mul _ am.enorm]
    apply lintegral_mono
    intro z
    obtain ⟨U,hU,u⟩ := c z
    change (∑' g : eff33 n, K.indicator (fun w => ‖a w‖ₑ) (g • z)) ≤ (T.card : ℝ≥0∞)*‖a z‖ₑ
    rw [tsum_eq_sum (f:=fun g : eff33 n => K.indicator (fun w => ‖a w‖ₑ) (g • z)) (s:=U) (fun g i => indicator_of_notMem (fun v => i (u g v)) _)]
    refine (Finset.sum_le_sum (g:=fun _ => ‖a z‖ₑ) ?_).trans ?_
    · intro g _
      by_cases w : g • z ∈ K
      · rw [indicator_of_mem w,a1 g]
      rw [indicator_of_notMem w]
      exact bot_le
    rw [Finset.sum_const,nsmul_eq_mul]
    gcongr
  · exact fun g => ((am.enorm.indicator h.measurableSet).comp
      (measurable_const_smul g)).aemeasurable

structure Lifted (n : ℕ) (a : ℍ → ℝ) : Prop where
  orb : Orb n a
  meas : Measurable a
  int : Integrable a (area43 n)
  localInt : LocallyIntegrable a volume

theorem lift_real (sf : Squarefree n) (f : ℍ → ℝ) (m : Measurable f)
    (i : Integrable f (area43 n)) :
    ∃ a, Lifted n a ∧ f =ᵐ[area43 n] a := by
  let a := fold n ((region33 n).indicator f)
  have h : f =ᵐ[area43 n] a := by
    filter_upwards [ae_restrict_mem (actual33 sf).meas] with z hz
    exact (fold_val sf f hz).symm
  have u := i.congr h
  have b := measurable_fold n (m.indicator (actual33 sf).meas)
  exact ⟨a,⟨orbit _ _,b,u,loc sf (orbit _ _) b u⟩,h⟩

theorem unfold_pair (sf : Squarefree n) (v : Lifted n a) (c : Continuous p)
    (h : HasCompactSupport p) :
    (∫ z, p z * a z) = ∫ z in region33 n, fold n p z * a z := by
  have j : Integrable (fun z => p z*a z) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((v.localInt.continuous_mul c).integrableOn_isCompact h)
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
  obtain ⟨M,l⟩ := h.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨C,u⟩ := folded n (k:=fun z => (p z:ℂ)) h
    (fun _ hz => by rw [image_eq_zero_of_notMem_tsupport hz];simp)
    ⟨max M 0,fun z => by
      rw [Complex.norm_real]
      by_cases hz : z ∈ tsupport p
      · exact (l _ hz).trans (le_max_left _ _)
      rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact le_max_right _ _⟩
  simp only [Complex.norm_real] at u
  have m (g : eff33 n) : Measurable (fun y => p (g • y)) :=
    c.measurable.comp (measurable_const_smul g)
  let B (g : eff33 n) (y : ℍ) := ‖p (g • y)‖ * ‖a y‖
  have i : Integrable (fun y => ∑' g, B g y) (area43 n) := by
    apply (v.int.norm.const_mul C).mono'
      (Measurable.tsum (fun g => (m g).norm.mul v.meas.norm)).aestronglyMeasurable
    filter_upwards with y
    simp only [Pi.mul_apply,tsum_mul_right]
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (u y).2 (norm_nonneg _)
  have t := hasSum_integral_of_dominated_convergence (μ:=area43 n) (F:=fun g y => p (g • y)*a y)
    (f:=fun y => fold n p y * a y) B
    (fun g => ((m g).mul v.meas).aestronglyMeasurable)
    (fun g => Eventually.of_forall fun y => (norm_mul _ _).le)
    (Eventually.of_forall fun y => (u y).1.mul_right _)
    i (Eventually.of_forall fun y => (u y).1.of_norm.hasSum.mul_right _)
  rw [(actual33 sf).domain.integral_eq_tsum'' _ j]
  simp_rw [v.orb _ _]
  exact t.tsum_eq
end MX92
