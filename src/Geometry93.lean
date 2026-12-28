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

theorem compact_cap (sf : Squarefree n) (Y : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z, live z → ht z ≤ Y →
      ∃ a ∈ Gamma0 n, a • z ∈ K := by
  obtain ⟨t,h,e⟩ := reps38 sf
  refine ⟨⋃ g ∈ t, (fun z : ℍ => g • z) '' truncatedFundamentalDomain Y,
    h.isCompact_biUnion (fun a _ => (isCompact_truncatedFundamentalDomain Y).image
      (gIso36 a).continuous),fun z j v => ?_⟩
  obtain ⟨b,hb,q⟩ := e (tag z)
  refine ⟨_,(Gamma0 n).inv_mem q,mem_iUnion₂.mpr ⟨b,hb,base z,
    ⟨⟨(tag_spec j).1.le,(tag_spec j).2.le⟩,?_⟩,?_⟩⟩
  · rwa [ht,if_pos j] at v
  · simp [base,mul_smul]

theorem local_mass (sf : Squarefree n) {K : Set ℍ} (h : IsCompact K) :
    ∃ A : ℝ, 0≤A ∧ ∀ (f : ℍ → ℂ), Autom33 n false 0 f → Continuous f →
    ∀ x : H n, (x : ℍ → ℂ) =ᵐ[area43 n] f →
      (∫ w in K, ‖f w‖^2) ≤ A*‖x‖^2 := by
  obtain ⟨T,c⟩ := tiles n h
  refine ⟨T.card,by positivity,fun f a d x e => ?_⟩
  let F (z : ℍ) := ‖f z‖^2
  have i : Integrable F (area43 n) := by
    have v : MemLp f (↑(2:ℕ) : ℝ≥0∞) (area43 n) := by simpa using (Lp.memLp x).ae_eq e
    exact v.integrable_norm_pow (by decide)
  have j : (∫ z in K, F z) ≤ ∫ z in region33 n, (T.card:ℝ) * F z := by
    have m : Measurable F := d.norm.measurable.pow_const _
    have pos (z) : 0≤F z := sq_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall pos) m.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun z => mul_nonneg (Nat.cast_nonneg _) (pos z)))
      (i.const_mul _).aestronglyMeasurable]
    apply ENNReal.toReal_mono
    · exact ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun z => ofReal_le_enorm _))
        (i.const_mul (T.card:ℝ)).hasFiniteIntegral)
    rw [←lintegral_indicator h.measurableSet,(actual33 sf).domain.lintegral_eq_tsum'',←lintegral_tsum]
    · apply lintegral_mono
      intro z
      obtain ⟨U,r,u⟩ := c z
      dsimp only
      rw [tsum_eq_sum (f:=fun g : eff33 n => K.indicator (fun y => ENNReal.ofReal (F y)) (g • z))
        (s:=U) (fun g l => indicator_of_notMem (fun b => l (u g b)) _)]
      apply (Finset.sum_le_sum (g:=fun _ => ENNReal.ofReal (F z)) ?_).trans
      · rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        gcongr
      intro g _
      by_cases v : g • z ∈ K
      · rw [indicator_of_mem v];simp [F,(stable36 a).eff]
      rw [indicator_of_notMem v];exact bot_le
    exact fun g => ((m.ennreal_ofReal.indicator h.measurableSet).comp
      (measurable_const_smul g)).aemeasurable
  rw [integral_const_mul] at j
  exact j.trans_eq (congrArg (fun r => (T.card:ℝ)*r) (error43 e))
end MX93
