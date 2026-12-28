import Fac28
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open Metric
theorem tau_safe (u : ℝ) : zone (tau u) ∧ Complex.cosh (π*tau u) ≠ 0 := by
  refine ⟨by norm_num [zone,tau,kappa],?_⟩
  have hc : 0 < Real.cos (π/8) := by
    have := Real.pi_pos;apply Real.cos_pos_of_mem_Ioo;constructor <;> linarith
  have h := tau_cos u
  intro e
  rw [e,Complex.zero_re] at h
  exact (mul_pos (Real.cosh_pos _) hc).ne h
theorem tau_im (u : ℝ) : (tau u).im = -kappa := by simp [tau]
theorem tau_re (u : ℝ) : (tau u).re = u := by simp [tau]

theorem linkM (T : ℝ) (s : ℂ) (u : ℝ) :
    facM s (tau u)*baseW T (tau u) = integrand T s u := by
  rw [unravel (tau_safe u).1 (tau_safe u).2]
  unfold integrand quotient facM botG topG
  ring

theorem shiftM {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (hs : 0 < s.re) :
    Integrable (rawM T s) ∧ (∫ u, rawM T s u) = mell T s := by
  have h : DifferentiableOn ℂ (facM s) (down kappa) :=
    fun z hz => (fac_z (by linarith [show z.im ≤ 0 from hz.2] :
      0 < s.re/2-z.im)).differentiableWithinAt
  have g : Slow Complex.re (down kappa) (facM s) := by
    apply slow_fac (fun _ => s) id (a:=s.re/2) (b:=s.re/2+kappa)
      (A:=‖s‖) (B:=kappa) (by positivity) _ (fun _ _ => le_rfl)
    · intro z hz;rcases hz with ⟨h₁,h₂⟩
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      rw [abs_of_nonpos h₂];linarith
    · intro z hz;rcases hz with ⟨h₁,h₂⟩;change s.re/2-z.im ∈ _;constructor <;> linarith
  have q := contour ht (by norm_num [kappa] : 0 ≤ kappa) (by norm_num [kappa]) _
    h.continuousOn (h.mono fun _ e => Set.Ioo_subset_Icc_self e) g
  exact ⟨q.1,q.2.trans (integral_congr_ae (Eventually.of_forall (linkM T s)))⟩

theorem measGamma : Measurable Complex.Gamma := by
  have h : Measurable (fun z => ((Complex.Gamma z)⁻¹)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.measurable.inv
  simpa using h

theorem mell_holo {T : ℝ} (ht : 1 ≤ T) :
    DifferentiableOn ℂ (mell T) {s | s.re ∈ Set.Ioo (-10) 102} := by
  intro s hs
  obtain ⟨h₁,h₂⟩ := hs
  let S := (ball s 2) ×ˢ (Set.univ : Set ℝ)
  have hr {w : ℂ} (h : w ∈ ball s 2) : -12 < w.re ∧ w.re < 104 := by
    rw [mem_ball,dist_eq_norm] at h
    have b := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
    rw [Complex.sub_re] at b;constructor <;> linarith
  have g : Slow Prod.snd S (fun z => facM z.1 (tau z.2)) := by
    apply slow_fac Prod.fst (fun z => tau z.2) (a:=3) (b:=62)
      (A:=2+‖s‖) (B:=kappa) (by norm_num)
    · intro z hz;have ⟨l,u⟩ := hr hz.1
      rw [tau_im,kappa];constructor <;> linarith
    · intro z hz;have v := hz.1
      rw [mem_ball,dist_eq_norm] at v;linarith [norm_le_norm_sub_add z.1 s]
    · intro z _
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [tau_im,tau_re,abs_neg,abs_of_pos (by norm_num [kappa] : 0 < kappa),add_comm]
  obtain ⟨C,_,b⟩ := cool ht (g:=fun z : ℂ × ℝ => tau z.2)
    (fun z _ => (tau_safe _).1) (fun z _ => tau_re _) g
  have cm : Continuous (fun u => baseW T (tau u)) :=
    continuous_iff_continuousAt.mpr fun u => (base_diff (tau_safe u).1 T).continuousAt.comp
      (show ContinuousAt tau u by unfold tau;fun_prop)
  let F := fun w u => facM w (tau u)*baseW T (tau u)
  have hm (w : ℂ) : AEStronglyMeasurable (F w) volume := by
    have mg := measGamma
    apply Measurable.aestronglyMeasurable
    unfold F facM
    apply Measurable.mul _ cm.measurable
    unfold tau;fun_prop
  have e : mell T = fun w => ∫ u, F w u := by
    funext w;exact integral_congr_ae (Eventually.of_forall fun u => (linkM T w u).symm)
  rw [e]
  apply DifferentiableAt.differentiableWithinAt
  apply holo_integral F (by norm_num : (0:ℝ)<1) hm _ (fading_int.const_mul C)
  · filter_upwards with u
    intro w hw
    exact b (w,u) ⟨by simpa using hw,Set.mem_univ _⟩
  · filter_upwards with u
    intro w hw
    have hw' := hr (w:=w) (by simpa using hw)
    exact (fac_s (by rw [tau_im,kappa];linarith [hw'.1] :
      0 < w.re/2-(tau u).im)).mul_const _

end Spec

end Estimate
end MX19
