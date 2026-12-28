import Area37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


variable {s : ℝ} {f : ℍ → ℝ}
theorem ball37meas (z : ℍ) (s : ℝ) : MeasurableSet (ball37 z s) :=
  measurableSet_lt (u37cont z).measurable measurable_const

theorem ball37int (h : Continuous f) (z : ℍ) (e : 0 < s) :
    IntegrableOn f (ball37 z s) := by
  rw [ball37eq z e]
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall z (r37 s))).mono_set
    Metric.ball_subset_closedBall

theorem flat37 (z : ℍ) (e : 0 < s) :
    B37 (fun w => w.im^2) z s = s * (z.im^2 * π * (s+2)) := by
  refine (integral37 (fun w : ℂ => w.im^2) (ball37 z s)).trans ?_
  have g : (∫ w in ((↑) : ℍ → ℂ) '' ball37 z s, w.im^2 / w.im^2) =
      ∫ _w in ((↑) : ℍ → ℂ) '' ball37 z s, (1:ℝ) := by
    apply setIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
      (ball37meas z s))
    rintro _ ⟨w,_,rfl⟩
    exact div_self (pow_ne_zero 2 w.im_ne_zero)
  have p := Real.sinh_pos_iff.mpr (r37pos e)
  rw [g,ball37eq z e,UpperHalfPlane.image_coe_ball,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_pos z.im_pos p).le,mul_pow,Real.sinh_sq,r37,
    Real.cosh_arcosh (by linarith)]
  change z.im^2 * ((1+s)^2-1) * π = _
  ring

theorem center37 (h : Continuous f) (z : ℍ) :
    Tendsto (fun s => B37 f z s / s) (𝓝[>] 0) (𝓝 (2*π*f z)) := by
  let g (w : ℍ) := f w / w.im^2
  have u : Continuous g := h.div (UpperHalfPlane.continuous_im.pow 2) (fun w => pow_ne_zero _ w.im_ne_zero)
  let a (s : ℝ) := z.im^2 * π * (s+2)
  let l := g z * a 0
  have he : l = 2*π*f z := by
    have := z.im_ne_zero
    unfold l g a
    field_simp
    ring
  have t : Tendsto (fun s => g z * a s) (𝓝[>] 0) (𝓝 l) :=
    (show Continuous (fun s => g z * a s) by unfold a;fun_prop).continuousWithinAt
  have err : Tendsto (fun s => B37 f z s / s - g z * a s) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have b : 0 < a 1 := by unfold a;positivity
    let δ := ε / (2*a 1)
    have hd : 0 < δ := by unfold δ;positivity
    obtain ⟨r,hr,w⟩ := Metric.continuousAt_iff.mp (u.continuousAt (x:=z)) δ hd
    filter_upwards [self_mem_nhdsWithin,r37zero.eventually (gt_mem_nhds hr),
      Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs hs' hs₁
    have sp : 0 < s := hs
    have j : IntegrableOn (fun w : ℍ => w.im^2) (ball37 z s) :=
      ball37int (UpperHalfPlane.continuous_im.pow 2) z sp
    have v : ‖B37 f z s - g z * B37 (fun w => w.im^2) z s‖ ≤
        δ * B37 (fun w => w.im^2) z s := by
      rw [B37,B37,← integral_const_mul,← integral_const_mul,← integral_sub
        (ball37int h z sp) (j.const_mul _)]
      apply norm_integral_le_of_norm_le (j.const_mul δ)
      filter_upwards [ae_restrict_mem (ball37meas z s)] with y hy
      rw [ball37eq _ sp,Metric.mem_ball] at hy
      have q := w (hy.trans hs')
      rw [dist_eq_norm] at q
      have n := y.im_ne_zero
      have e : f y - g z * y.im^2 = (g y - g z)*y.im^2 := by
        rw [sub_mul];unfold g;rw [div_mul_cancel₀ _ (pow_ne_zero _ n)]
      rw [e,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right q.le (sq_nonneg _)
    rw [flat37 z sp] at v
    change ‖_ - g z * (s*a s)‖ ≤ δ * (s*a s) at v
    have d : B37 f z s / s - g z * a s = (B37 f z s - g z * (s*a s)) / s := by
      field_simp
    rw [dist_zero_right,d,norm_div,Real.norm_of_nonneg sp.le,div_lt_iff₀ sp]
    apply v.trans_lt
    have q : a s ≤ a 1 := by
      unfold a
      exact mul_le_mul_of_nonneg_left (by linarith [hs₁.2]) (by positivity)
    have b' : δ * a 1 < ε := by unfold δ;field_simp;linarith
    nlinarith [mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left q hd.le).trans_lt b') sp]
  simpa only [sub_add_cancel,zero_add,he] using err.add t

end Spec
end Estimate
end MX19
