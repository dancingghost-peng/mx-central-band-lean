import Approx91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX90
structure Box (R : ℝ) where
  read : Sq → ℍ
  write : ℍ → Sq
  cr : Continuous read
  cw : Continuous write
  matchOn : ∀ w : ℍ, dist center w ≤ R → read (write w) = w

theorem boxing (R : ℝ) : Nonempty (Box R) := by
  let m (w : ℍ) := |w.re|+w.im+w.im⁻¹
  have c : Continuous m := by
    unfold m
    exact (UpperHalfPlane.continuous_re.abs.add UpperHalfPlane.continuous_im).add
      (UpperHalfPlane.continuous_im.inv₀ fun w => w.im_ne_zero)
  obtain ⟨A,h⟩ := (isCompact_closedBall center R).exists_bound_of_continuousOn c.continuousOn
  let M := max A 1
  have l : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let read (x : Sq) := point38 (2*M*x.1.val-M)
    (lt_of_lt_of_le (inv_pos.mpr l) (le_max_left M⁻¹ (M*x.2.val)))
  let write (w : ℍ) : Sq := (projIcc 0 1 zero_le_one ((w.re+M)/(2*M)),
      projIcc 0 1 zero_le_one (w.im/M))
  refine ⟨⟨read,write,?_,?_,?_⟩⟩
  · apply continuous_induced_rng.mpr
    change Continuous (fun x : Sq =>
      (⟨2*M*x.1.val-M,max M⁻¹ (M*x.2.val)⟩ : ℂ))
    rw [show (fun x : Sq => (⟨2*M*x.1.val-M,max M⁻¹ (M*x.2.val)⟩ : ℂ)) =
      fun x => ((2*M*x.1.val-M:ℝ):ℂ) + ↑(max M⁻¹ (M*x.2.val))*Complex.I by
      funext x;apply Complex.ext <;> simp]
    fun_prop
  · exact (continuous_projIcc.comp (show Continuous (fun w : ℍ => (w.re+M)/(2*M)) by
      fun_prop)).prodMk (continuous_projIcc.comp (show Continuous (fun w : ℍ => w.im/M) by fun_prop))
  intro w hw
  have e := h w (by rwa [Metric.mem_closedBall,dist_comm])
  have b : |w.re|+w.im+w.im⁻¹ ≤ M := (le_abs_self (m w)).trans
    ((by simpa only [Real.norm_eq_abs] using e : |m w| ≤ A).trans (le_max_left _ _))
  have y := w.im_pos
  have t := inv_pos.mpr y
  have r := abs_nonneg w.re
  have d : (w.re+M)/(2*M) ∈ Icc (0:ℝ) 1 := by
    constructor
    · apply div_nonneg _ (by positivity)
      linarith [neg_le_abs w.re]
    rw [div_le_iff₀ (by positivity : 0<2*M)]
    linarith [le_abs_self w.re]
  have g : w.im/M ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ l).mpr (by linarith)⟩
  have k : M⁻¹ ≤ w.im := by
    rw [inv_le_comm₀ l y];linarith
  unfold read write
  rw [projIcc_of_mem _ d,projIcc_of_mem _ g]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change 2*M*((w.re+M)/(2*M))-M=w.re
    field_simp;ring
  · change max M⁻¹ (M*(w.im/M)) = w.im
    rw [mul_div_cancel₀ _ l.ne',max_eq_right k]

def massMeasure (R : ℝ) : Measure ℍ := volume.withDensity
  (fun w => ENNReal.ofReal (cut R (dist center w)))

theorem finiteCut (p : Point) (R : ℝ) : IsFiniteMeasure (massMeasure R) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact ((mass_int p center).mono'
    ((limited R).1.comp (measurable_const.dist measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg ((limited R).2 _).1]
      exact ((limited R).2 _).2)).hasFiniteIntegral

def chart (p : Point) {R : ℝ} (b : Box R) : Chart where
  μ := (massMeasure R).map b.write
  fin := by let := finiteCut p R;infer_instance
  X x := (b.read x).re
  Y x := (b.read x).im
  cx := UpperHalfPlane.continuous_re.comp b.cr
  cy := UpperHalfPlane.continuous_im.comp b.cr
  pos _ := UpperHalfPlane.im_pos _

theorem realizes (p : Point) {R : ℝ} (b : Box R) {f : ℍ → ℂ} (c : Continuous f)
    (g : G33) : Slash33 false 0 g (trunc R f) = average (chart p b) (Slash33 false 0 g f) := by
  funext z
  have h (v : ℍ → ℂ) (u : ℍ) : Slash33 false 0 g v u = v (g • u) := by
    simp [Slash33,phase33]
  let v (w : ℍ) := f (g • affine z w)
  have cv : Continuous v :=
    c.comp ((gIso36 g).continuous.comp (ca.comp (continuous_const.prodMk continuous_id)))
  rw [h,trunc,change_frame]
  change _ = ∫ x, Slash33 false 0 g f (affine z (b.read x)) ∂(massMeasure R).map b.write
  simp_rw [h]
  change _ = ∫ x, (v ∘ b.read) x ∂(massMeasure R).map b.write
  rw [integral_map b.cw.measurable.aemeasurable (cv.comp b.cr).aestronglyMeasurable,
    massMeasure,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun w => ENNReal.ofReal (cut R (dist center w))) from
        ((limited R).1.comp (measurable_const.dist measurable_id)).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal ((limited R).2 _).1,Complex.real_smul]
  by_cases e : dist center w ≤ R
  · rw [b.matchOn w e]
  simp [cut,e]
end MX91
