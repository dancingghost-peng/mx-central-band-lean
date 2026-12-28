import Damp29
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

theorem interpolate29 {d : ℝ} (hd : |d| = 1) {f : ℂ → ℂ}
    (hf : ∀ z ∈ box29, DifferentiableAt ℂ f z)
    (hg : Slow Complex.im box29 f)
    (he : ∀ n : ℕ, n ≤ 15 → ∀ z : ℂ, z.re = 1/2+n →
      ‖f z‖ ≤ edge29*Real.exp (d*level29 z.re z.im))
    {n : ℕ} (hn : n < 15) {w : ℂ} (hw : w ∈ tile29 n) :
    ‖f w‖ ≤ G29 * Real.exp (d*level29 w.re w.im) := by
  let F := fun z => f z * Complex.exp (twist29 n d w.im z)
  have hf' (z : ℂ) (hz : z ∈ tile29 n) : DifferentiableAt ℂ F z := by
    apply (hf z (tile_sub hn hz)).mul
    apply DifferentiableAt.cexp
    unfold twist29
    fun_prop
  have hgf : Slow Complex.im (tile29 n) f := by
    obtain ⟨C,b,hC,hb,h⟩ := hg
    exact ⟨C,b,hC,hb,fun z hz => h z (tile_sub hn hz)⟩
  have hF (z : ℂ) (hz : z ∈ tile29 n)
      (h : ‖f z‖ ≤ edge29*Real.exp (d*level29 z.re z.im)) : ‖F z‖ ≤ G29 := by
    unfold F
    rw [norm_mul,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
    rw [mul_assoc,← Real.exp_add,G29]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (tilt_cost hn hd w.im hz)) edge_pos.le
  have l (z : ℂ) (hz : z.re = 1/2+n) : ‖F z‖ ≤ G29 :=
    hF _ ⟨hz.ge,by linarith⟩ (he _ hn.le _ hz)
  have r (z : ℂ) (hz : z.re = 1/2+n+1) : ‖F z‖ ≤ G29 :=
    hF _ ⟨by linarith,hz.le⟩ (he (n+1) hn _ (by push_cast;linarith))
  have v := strip29 hf' (hgf.mul (tilt_slow hn hd w.im)) l r hw
  unfold F at v
  rw [norm_mul,Complex.norm_exp] at v
  have h0 : 0 < G29 := mul_pos edge_pos (Real.exp_pos _)
  apply ((le_div_iff₀ (Real.exp_pos _)).mpr v).trans
  rw [div_eq_mul_inv,← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (tilt_eval _ _ _)) h0.le

end Spec

end Estimate
end MX19
