import Rectangle
import Decay
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ}

theorem shifted {f : ℝ → ℂ} (hf : Integrable f) (z : ℝ) (g : Test) :
    (∫ v, 𝓕 f (z+v) * g.f v) = ∫ w, translate f z w * 𝓕 g.f w := by
  have hI : Integrable (translate f z) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul
      (show Continuous (fun t => (𝐞 (-(z*t)) : ℂ)) from by
        simp only [fourierChar_apply]; fun_prop).aestronglyMeasurable)
    filter_upwards with t
    simp [Circle.norm_coe]
  rw [← exchange hI g.int]
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with w
  simp only [translate,mul_add,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul,Circle.smul_def,
    smul_eq_mul,mul_comm w z]
  ring

theorem cut_int {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) : Integrable (cut f n) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr hf.integrableOn_Ioc

theorem Raw.tested (h : Raw H m C) (z : ℝ) (g : Test) :
    (∫ v, ((Real.exp (4*(z+v)):ℂ) * 𝓕 (row m height) (z+v)) * g.f v) =
    ∫ w, translate (row m 0) z w * 𝓕 g.f w := by
  let f := row m 0
  let B := (∫ t, ‖row m height t‖) + 2*C*height
  have hc : Continuous f := h.ct 0 ⟨le_rfl,height_pos.le⟩
  have hg := g.sm.continuous
  have hF (n : ℕ) : Continuous (𝓕 (cut f n)) := by
    exact VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner (cut_int hc n)
  have hbound : Integrable (fun v => Real.exp (4*|z+v|)*B * ‖g.f v‖) :=
    (show Continuous _ from by fun_prop).integrable_of_hasCompactSupport
      (g.cp.norm.mul_left (f:=fun v => Real.exp (4*|z+v|)*B))
  have hL := tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ => fun v => 𝓕 (cut f n) (z+v) * g.f v)
    (f := fun v => ((Real.exp (4*(z+v)):ℂ) * 𝓕 (row m height) (z+v)) * g.f v)
    _ (fun n => ((hF n |>.comp (continuous_const.add continuous_id')).mul hg).aestronglyMeasurable)
    hbound (by
      intro n
      filter_upwards with v
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.cut_le _ n) (norm_nonneg _)) (by
      filter_upwards with v
      exact (h.main_lim _).mul_const _)
  let G := fun w => translate f z w * 𝓕 g.f w
  have hG : Integrable G := by
    have h1 : Integrable (𝓕 g.f) := (𝓕 g.sch).integrable
    have h2 : Continuous (translate f z) := by
      unfold translate
      simp only [fourierChar_apply]
      fun_prop
    apply (h1.norm.const_mul C).mono' (h2.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    filter_upwards with w
    rw [Pi.mul_apply,norm_mul,translate,norm_mul,Circle.norm_coe,mul_one]
    exact mul_le_mul_of_nonneg_right (h.bd 0 ⟨le_rfl,height_pos.le⟩ w) (norm_nonneg _)
  have he (n : ℕ) : (∫ v, 𝓕 (cut f n) (z+v) * g.f v) = ∫ w in -(n:ℝ)..(n:ℝ), G w := by
    rw [shifted (cut_int hc _) z g,intervalIntegral.integral_of_le (by simp),
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with w
    simp only [G,translate,cut,indicator_mul_left]
  simp only [he] at hL
  exact tendsto_nhds_unique hL (intervalIntegral_tendsto_integral hG
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop)

def Raw.toBK (h : Raw H m C) : BK H C where
  one := row m 0
  neg := row m height
  pos := h.pos
  main := by
    refine ⟨h.ct 0 ⟨le_rfl,height_pos.le⟩,fun w => ?_,?_⟩
    · simpa using h.bd 0 ⟨le_rfl,height_pos.le⟩ w
    intro z g
    rw [← h.tested z (g.scale (-(1/2))), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [h.inv]
    have he : 7/2*(z+v) = -(1/2)*z + 4*(z+v) + -(1/2)*v := by ring
    simp only [Test.scale,he,Real.exp_add,Complex.ofReal_mul]
    ring
  left := by
    refine ⟨h.ct height ⟨height_pos.le,le_rfl⟩,h.left,?_⟩
    intro z g
    rw [← shifted h.int z (g.scale (7/2)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    simp only [h.inv,Test.scale,mul_add,Real.exp_add,Complex.ofReal_mul]
    ring
end MX18
