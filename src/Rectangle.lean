import Strip
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ}

def cut (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ := (Ioc (-(n:ℝ)) n).indicator f

theorem fourier_cut (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    𝓕 (cut f n) x = ∫ t in -(n:ℝ)..(n:ℝ), translate f x t := by
  rw [Real.fourier_real_eq,intervalIntegral.integral_of_le (by simp)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc (-(n:ℝ)) n <;>
    simp [cut,translate,ht,Circle.smul_def,mul_comm]

theorem Raw.rect (h : Raw H m C) (x : ℝ) (n : ℕ) :
    𝓕 (cut (row m 0) n) x =
    (Real.exp (4*x):ℂ) * 𝓕 (cut (row m height) n) x -
      Complex.I * side m x n + Complex.I * side m x (-n) := by
  have h0 : 2*π*height = 4 := by unfold height; field_simp; ring
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (twistC m x)
    (-(n:ℂ)) (n+(height:ℂ)*Complex.I) (by
      apply (h.holo_twist x).mono
      intro z hz
      have he := hz.2
      simpa [uIcc_of_le height_pos.le] using he)
  simp only [Complex.neg_re,Complex.ofReal_re,Complex.add_re,Complex.mul_I_re,
    Complex.ofReal_im,Complex.neg_im,Complex.add_im,Complex.mul_I_im,
    Complex.natCast_re,Complex.natCast_im,neg_zero,add_zero,zero_add,smul_eq_mul] at he
  change (((∫ t in -(n:ℝ)..(n:ℝ), row (twistC m x) 0 t) -
    (∫ t in -(n:ℝ)..(n:ℝ), row (twistC m x) height t)) +
      Complex.I * side m x n) - Complex.I * side m x (-n) = 0 at he
  simp only [twist_eval,h0,mul_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,
    intervalIntegral.integral_const_mul] at he
  rw [fourier_cut,fourier_cut]
  linear_combination he

theorem fourier_cut_lim {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Tendsto (fun n : ℕ => 𝓕 (cut f n) x) atTop (𝓝 (𝓕 f x)) := by
  have he : 𝓕 f x = ∫ t, translate f x t := by
    rw [Real.fourier_real_eq]
    simp only [translate,Circle.smul_def,smul_eq_mul,mul_comm]
  have hI : Integrable (translate f x) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul
      (show Continuous (fun t => (𝐞 (-(x*t)) : ℂ)) from by
        simp only [fourierChar_apply]; fun_prop).aestronglyMeasurable)
    filter_upwards with t
    simp [Circle.norm_coe]
  simp only [fourier_cut,he]
  exact intervalIntegral_tendsto_integral hI (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop

theorem Raw.main_lim (h : Raw H m C) (x : ℝ) :
    Tendsto (fun n : ℕ => 𝓕 (cut (row m 0) n) x) atTop
      (𝓝 ((Real.exp (4*x):ℂ) * 𝓕 (row m height) x)) := by
  simp only [h.rect]
  simpa using (((fourier_cut_lim h.int x).const_mul (Real.exp (4*x):ℂ)).sub
    ((h.side_lim x 1 (by simp)).const_mul Complex.I)).add
      ((h.side_lim x (-1) (by simp)).const_mul Complex.I)

theorem fourier_cut_le {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) (n : ℕ) :
    ‖𝓕 (cut f n) x‖ ≤ ∫ t, ‖f t‖ := by
  rw [Real.fourier_real_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
  exact integral_mono (hf.indicator measurableSet_Ioc).norm hf.norm
    (by intro t; by_cases ht : t ∈ Ioc (-(n:ℝ)) n <;> simp [cut,ht])

theorem Raw.cut_le (h : Raw H m C) (x : ℝ) (n : ℕ) :
    ‖𝓕 (cut (row m 0) n) x‖ ≤ Real.exp (4*|x|) *
      ((∫ t, ‖row m height t‖) + 2*C*height) := by
  rw [h.rect]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) (by norm_num : (0:ℝ) ≤ 4))
  exact (add_le_add (add_le_add (mul_le_mul he (fourier_cut_le h.int x n)
    (norm_nonneg _) (Real.exp_pos _).le) (h.side_le x n)) (h.side_le x (-n))).trans (le_of_eq (by ring))
end MX18
