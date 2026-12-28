import Tested
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ}

/-- H(x) = K(exp(x/2)). Its Mellin line, including the factor 2 in
the change of variable, is the inverse Fourier transform of damp H. -/
def damp (H : ℝ → ℂ) (x : ℝ) := (Real.exp (-(7/2)*x):ℂ)*H x

/-- Blomer--Khan (6.2), restricted to the closed strip -7 ≤ σ ≤ 1,
together with the definition of the transform on the bottom Mellin line.
No inversion statement or twisted integral is a field. -/
structure MellinData (H : ℝ → ℂ) (m : ℂ → ℂ) (C : ℝ) : Prop where
  cont : Continuous (damp H)
  int : Integrable (damp H)
  id : row m height = 𝓕⁻ (damp H)
  holo : DifferentiableOn ℂ m {z | z.im ∈ Icc 0 height}
  pos : 0 ≤ C
  growth : ∀ y ∈ Icc 0 height, ∀ t, ‖row m y t‖ ≤ C*(1+|t|)^(-(4*π*y))

theorem MellinData.left_bound (h : MellinData H m C) (t : ℝ) :
    ‖row m height t‖ ≤ C*(1+‖t‖)^(-(8:ℝ)) := by
  have he : 4*π*height = 8 := by unfold height; field_simp; ring
  simpa only [he,Real.norm_eq_abs] using h.growth height ⟨height_pos.le,le_rfl⟩ t

theorem MellinData.left_int (h : MellinData H m C) : Integrable (row m height) := by
  have hc : Continuous (row m height) := by
    apply h.holo.continuousOn.comp_continuous (f := fun t : ℝ => (t:ℂ) + height*Complex.I)
    · fun_prop
    · intro t; simp [height_pos.le]
  exact ((integrable_one_add_norm (E:=ℝ) (r:=8) (μ:=volume)
    (by norm_num)).const_mul C).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall h.left_bound)

theorem MellinData.invert (h : MellinData H m C) (x : ℝ) :
    H x = (Real.exp (7/2*x):ℂ) * 𝓕 (row m height) x := by
  have hi := h.left_int
  rw [h.id] at hi
  have hj := hi.comp_neg
  simp only [Real.fourierInv_eq_fourier_neg,neg_neg] at hj
  rw [h.id,h.int.fourier_fourierInv_eq hj h.cont.continuousAt,damp,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,
    Complex.ofReal_one,one_mul]

theorem MellinData.raw (h : MellinData H m C) : Raw H m C := by
  refine ⟨h.holo,h.pos,?_,?_,?_,h.left_int,h.invert⟩
  · intro y hy t
    have := hy.1
    exact (h.growth y hy t).trans (mul_le_of_le_one_right h.pos
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr (by positivity))))
  · intro y hy s hs
    have hp := hy.1
    have hb : Tendsto (fun n : ℕ => 1+|s*(n:ℝ)|) atTop atTop := by
      simp only [abs_mul,hs,one_mul,Nat.abs_cast]
      exact tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ 1+n by linarith)
        tendsto_natCast_atTop_atTop
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      h.growth y (Ioc_subset_Icc_self hy) (s*n)) (by
        simpa using (((tendsto_rpow_neg_atTop (by positivity : 0 < 4*π*y)).comp hb).const_mul C))
  · intro t
    have hb := h.left_bound t
    rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← div_eq_mul_inv] at hb
    exact (le_div_iff₀ (by positivity)).mp hb
end MX18
