import J28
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

def piece (T y u : ℝ) := JF (Real.log y) u * baseW T u

theorem jc_contour {T : ℝ} (ht : 1 ≤ T) (y : ℝ) :
    Integrable (piece T y) ∧ (∫ u, piece T y u) =
    ∫ u, JF (Real.log y) (shifted4 u)*baseW T (shifted4 u) := by
  have g : Slow Complex.re (down 4) (JF (Real.log y)) :=
    slow_jc (fun _ => ↑(Real.log y)) id (A:=‖(Real.log y:ℂ)‖)
      (fun _ _ => le_rfl) (fun _ h => h) (fun _ _ => rfl)
  unfold piece shifted4
  simpa only [Complex.ofReal_ofNat] using!
    contour ht (by norm_num : (0:ℝ) ≤ 4) (by norm_num) _ (jc_u _ 4) (jc_d _ 4) g

theorem base_real (T u : ℝ) :
    baseW T u = (Real.cosh (π*u):ℂ)⁻¹ * ((testT T u:ℂ)*u) := by
  have e : Complex.cosh (π*(u:ℂ)) = ↑(Real.cosh (π*u)) := by rw [Complex.ofReal_cosh,Complex.ofReal_mul]
  have h := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (π*u)).ne'
  rw [unravel (by simp [zone]) (by rw [e];exact h),e,hk_real]

theorem piece_eq {y : ℝ} (hy : 0 < y) (T u : ℝ) :
    piece T y u = Complex.I/π * besselJ (orderP u) (4*π*y) *
      ((Real.cosh (π*u):ℂ)⁻¹ * ((testT T u:ℂ)*u)) := by
  rw [piece,evalJ hy (by simp),base_real];rfl

theorem reflect_piece {y : ℝ} (hy : 0 < y) (T u : ℝ) :
    jPlus y u * (MX18.density T u:ℂ) = (piece T y u+piece T y (-u))/2 := by
  have ev : (testT T (-u):ℂ)=(testT T u:ℂ) := by rw [← hk_real,← hk_real,Complex.ofReal_neg,hk_even]
  rw [piece_eq hy,piece_eq hy,ev,show orderP (-u) = -2*Complex.I*u by
    unfold orderP;push_cast;ring,orderP,Complex.ofReal_neg,mul_neg,Real.cosh_neg]
  by_cases b : Real.sinh (π*u) = 0
  · have hu := (mul_eq_zero.mp (Real.sinh_eq_zero.mp b)).resolve_left Real.pi_pos.ne'
    simp [hu,jPlus]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (π*u)).ne'
  have hs := Complex.ofReal_ne_zero.mpr b
  rw [jPlus,MX18.density,Real.tanh_eq_sinh_div_cosh,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp
  ring

theorem kernel_fold {T y : ℝ} (ht : 1 ≤ T) (hy : 0 < y) :
    kernelT T y = ∫ u, piece T y u := by
  have hi := (jc_contour ht y).1
  rw [kernelT,show (fun u => jPlus y u * (MX18.density T u:ℂ)) =
    fun u => (piece T y u+piece T y (-u))/2 by funext u;exact reflect_piece hy T u,
    integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self (piece T y) volume]
  ring

theorem moved_four {T : ℝ} (ht : 1 ≤ T) : BesselMove T := by
  intro y hy
  rw [kernel_fold ht hy,(jc_contour ht _).2]
  apply integral_congr_ae
  filter_upwards with u
  have e : Complex.cosh (π*shifted4 u) = (Real.cosh (π*u):ℂ) := by
    rw [show (π:ℂ)*shifted4 u = ↑(π*u:ℝ)-2*π*Complex.I-2*π*Complex.I by
      unfold shifted4;push_cast;ring,Complex.cosh_periodic.sub_eq,Complex.cosh_periodic.sub_eq,
      Complex.ofReal_cosh]
  have b := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (π*u)).ne'
  rw [evalJ hy (by simp [shifted4]),unravel (by norm_num [zone,shifted4])
    (by rw [e];exact b),e,moved]
  ring

end Spec

end Estimate
end MX19
