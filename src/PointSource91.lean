import Identity91
import Layer91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f g : ℍ → ℝ} {z : ℍ} {M : ℝ}

theorem point_real (r : Radial) (c : Continuous f) (u : Continuous g)
    (b : ∀ w, |f w|≤M) (a : ∀ w, |g w|≤M) (h : moment f g z) :
    (∫ w, kernel z w * (f w + g w)) = f z := by
  have i := layer_int r z c b
  have j := layer_int r z u a
  have v := primitive (initial r c u h) (fun _ e => wronskian r c u h e)
    (i.add j).neg (distant r c b z)
  simp only [zero_sub,integral_neg,neg_inj] at v
  simp_rw [mul_add]
  rw [integral_add (layer_plane r z c b) (layer_plane r z u a),slices r z c b,slices r z u a,
    ←integral_add i j]
  exact v

theorem point (r : Radial) : Point := by
  rintro f c u d ⟨A,b⟩ z
  have ik : Integrable (kernel z) := by
    simpa using layer_plane (f:=fun _ => 1) (M:=1) r z continuous_const (by simp)
  have i : Integrable (fun w => (kernel z w:ℂ)*(f+lap f) w) := by
    apply (ik.mul_const A).mono'
      ((Complex.measurable_ofReal.comp (km z)).mul (c.add u).measurable).aestronglyMeasurable
    filter_upwards with w
    change ‖(kernel z w:ℂ)*(f+lap f) w‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kn z w)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (b w)) (kn z w)
  have q (P : ℂ → ℝ) (p : Continuous P) (e : ∀ x, |P x| ≤ ‖x‖)
      (j : ∀ w, H37 w → ContDiffAt ℝ 2 (coord37 f P) w)
      (j' : ∀ w : ℍ, laplace37 (coord37 f P) w = P (lap f w)) :
      (∫ w, kernel z w * (P (f w) + P (lap f w))) = P (f z) := by
    have x : onH37 (coord37 f P) = fun w => P (f w) := funext (coord37val f P)
    have y : onH37 (laplace37 (coord37 f P)) = fun w => P (lap f w) := funext j'
    have a := general j (by rw [x];exact p.comp c) (by rw [y];exact p.comp u) z
    rw [x,y] at a
    exact point_real (M:=A) r (p.comp c) (p.comp u)
      (fun w => (e _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (b w)))
      (fun w => (e _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (b w))) a
  change (∫ w, (kernel z w:ℂ)*(f+lap f) w) = f z
  apply Complex.ext
  · refine (integral_re i).symm.trans ?_
    change (∫ w, ((kernel z w:ℂ)*(f+lap f) w).re) = _
    simpa only [Pi.add_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re] using! q _ Complex.continuous_re Complex.abs_re_le_norm
        (fun w h => (d w h).1) (fun _ => rfl)
  refine (integral_im i).symm.trans ?_
  change (∫ w, ((kernel z w:ℂ)*(f+lap f) w).im) = _
  simpa only [Pi.add_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im] using! q _ Complex.continuous_im Complex.abs_im_le_norm
      (fun w h => (d w h).2) (fun _ => rfl)
end MX91
