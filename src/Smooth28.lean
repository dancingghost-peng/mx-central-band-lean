import Fold28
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
def entireK (T : ℝ) (w : ℂ) := ∫ u : ℝ, JF w u * baseW T u
theorem base_cont (T : ℝ) : Continuous (fun u : ℝ => baseW T u) :=
  continuous_iff_continuousAt.mpr fun u => (base_diff (by simp [zone] : zone (u:ℂ)) T).continuousAt.comp
    Complex.continuous_ofReal.continuousAt
theorem entireK_diff {T : ℝ} (ht : 1 ≤ T) : Differentiable ℂ (entireK T) := by
  intro w
  let S := (ball w 2) ×ˢ (Set.univ : Set ℝ)
  have h : Slow Prod.snd S (fun z => JF z.1 z.2) := by
    apply slow_jc (α:=ℂ × ℝ) Prod.fst (fun z => ↑(z.2)) (A:=2+‖w‖)
    · intro p hp;have g := hp.1;rw [mem_ball,dist_eq_norm] at g
      linarith [norm_le_norm_sub_add p.1 w]
    · intro p _;norm_num [down]
    · intro p _;simp
  obtain ⟨C,_,b⟩ := cool ht (g:=fun z : ℂ × ℝ => ↑z.2)
    (fun z _ => by simp [zone]) (fun z _ => rfl) h
  apply holo_integral (fun z u => JF z u * baseW T u)
    (by norm_num : (0:ℝ)<1) _ _ (fading_int.const_mul C)
  · filter_upwards with u
    intro z hz
    exact b (z,u) ⟨by simpa using hz,Set.mem_univ _⟩
  · intro z
    have hc : Continuous (fun u : ℝ => JF z u) :=
      (jc_u z 4).comp_continuous Complex.continuous_ofReal fun u => by norm_num [down]
    exact (hc.mul (base_cont T)).aestronglyMeasurable
  · exact Eventually.of_forall fun u z _ =>
      (jc_w (z:=(u:ℂ)) (by simp) z).mul_const _

theorem kernel_smooth {T : ℝ} (ht : 1 ≤ T) : ContDiff ℝ ∞ (logKernel T) := by
  have e : logKernel T = fun x : ℝ => entireK T (↑(x/2:ℝ)) := by
    funext x
    rw [logKernel,kernel_fold ht (Real.exp_pos _)]
    simp only [entireK,piece,Real.log_exp]
  rw [e]
  exact ((entireK_diff ht).contDiff.restrict_scalars ℝ).comp
    (show ContDiff ℝ ∞ (fun x : ℝ => (↑(x/2:ℝ):ℂ)) from
      Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => x/2) by fun_prop))

end Spec

end Estimate
end MX19
