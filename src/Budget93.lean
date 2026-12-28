import Transport93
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

variable {f : ℍ → ℝ}
def run (n : ℕ) (f : ℍ → ℝ) (z : ℍ) := ∫ t in Ioc (0:ℝ) (n:ℝ), moved f t z

theorem path_cont (z : ℍ) : Continuous (location z) := by
  apply (gIso36 (tag z)).continuous.comp
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,UpperHalfPlane.coe_vadd]
  fun_prop
theorem moved_c (c : Continuous f) (z : ℍ) : Continuous (fun t => moved f t z) := by
  by_cases h : good z
  · simpa [moved,h,Function.comp_def] using c.comp (path_cont z)
  simp [moved,h];exact continuous_const
theorem moved_pos (p : ∀ z, 0≤f z) (t : ℝ) (z : ℍ) : 0≤moved f t z :=
  indicator_nonneg (fun _ _ => p _) _
theorem run_pos (n : ℕ) (p : ∀ z, 0≤f z) (z : ℍ) : 0 ≤ run n f z :=
  integral_nonneg fun t => moved_pos p t z

def Budget (n : ℕ) (C : ℝ) := ∀ f : ℍ → ℝ, MX92.Orb n f → Continuous f →
  (∀ z,0≤f z) → Integrable f (area43 n) → Integrable (run n f) (area43 n) ∧
    (∫ z, run n f z ∂area43 n) ≤ C * ∫ z, f z ∂area43 n

theorem budget (sf : Squarefree n) : ∃ C, 0≤C ∧ Budget n C := by
  obtain ⟨N,j⟩ := MX93.transfer sf
  refine ⟨(n:ℝ)*N,by positivity,fun F g c p i => ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) (n:ℝ))
  let : IsFiniteMeasure μ := by unfold μ;infer_instance
  let B := (N:ℝ) * ∫ z, F z ∂area43 n
  have st (t : ℝ) : Integrable (moved F t) (area43 n) ∧ (∫ z, moved F t z ∂area43 n) ≤ B := by
    have v := j F g c.measurable t
    have e : (∫⁻ z, ENNReal.ofReal (F z) ∂area43 n) = ENNReal.ofReal (∫ z, F z ∂area43 n) :=
      (ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall p)).symm
    rw [e,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at v
    have u : Integrable (moved F t) (area43 n) := by
      refine ⟨(moved_meas c.measurable _).aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (moved_pos p t))]
      exact v.trans_lt ENNReal.ofReal_lt_top
    rw [←ofReal_integral_eq_lintegral_ofReal u (Eventually.of_forall (moved_pos p _))] at v
    exact ⟨u,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg p))).mp v⟩
  have m := measurable_uncurry_of_continuous_of_measurable (u:=moved F)
    (moved_c c) (moved_meas c.measurable)
  have k : Integrable (Function.uncurry (moved F)) (μ.prod (area43 n)) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (st t).1,?_⟩
    apply (integrable_const B).mono' (m.norm.stronglyMeasurable.integral_prod_right' (ν:=area43 n)).aestronglyMeasurable
    filter_upwards with t
    simp only [Function.uncurry,Real.norm_of_nonneg (moved_pos p _ _)]
    rw [Real.norm_of_nonneg (integral_nonneg (f:=moved F t) (moved_pos p t))]
    exact (st t).2
  refine ⟨k.integral_prod_right,?_⟩
  change (∫ z, ∫ t, moved F t z ∂μ ∂area43 n) ≤ _
  rw [←integral_integral_swap k]
  apply (integral_mono k.integral_prod_left (integrable_const B) (fun t => (st t).2)).trans
  simp [B,μ,Measure.real,Real.volume_Ioc,mul_assoc]
end MX93
