import Angles28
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
def Jcoef := Complex.I / (π:ℂ) * (↑(Real.sqrt π):ℂ) / π
def argC (w : ℂ) := 4*(π:ℂ)*Complex.exp w
def ji (z : ℂ) := 1/2+2*Complex.I*z
def JF (w z : ℂ) :=
  Jcoef * Complex.exp (((Real.log (2*π):ℂ)+w)*(2*Complex.I*z)) *
    (Complex.Gamma (ji z))⁻¹ * arcF (argC w) z
def bareJ (y u : ℝ) := besselJ (orderP u) (4*π*y)

theorem evalJ {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z.im ≤ 0) :
    JF (Real.log y) z = Complex.I/π * besselJ (2*Complex.I*z) (4*π*y) := by
  have he : (((4*π*y:ℝ):ℂ)/2)^(2*Complex.I*z) =
      Complex.exp (((Real.log (2*π):ℂ)+Real.log y)*(2*Complex.I*z)) := by
    rw [show (((4*π*y:ℝ):ℂ)/2) = ↑(2*π*y:ℝ) by push_cast;ring,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : 2*π*y ≠ 0)),
      ← Complex.ofReal_log (by positivity),Real.log_mul (by positivity) hy.ne',Complex.ofReal_add]
  have e : arcF (argC (Real.log y)) z =
      ∫ a in Set.Ioo (0:ℝ) π, (Real.cos (4*π*y*Real.cos a):ℂ)*angZ (2*Complex.I*z) a := by
    simp only [arcF,angF,argC,← Complex.ofReal_exp,Real.exp_log hy,
      Complex.ofReal_cos,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [JF,e,poisson_general _ _ (by simp;linarith),prefZ,he,Jcoef,ji]
  simp only [div_eq_mul_inv]
  ring

theorem jc_u (w : ℂ) (a : ℝ) : ContinuousOn (JF w) (down a) := by
  have h : Continuous (fun z => (Complex.Gamma (ji z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (show Continuous ji by unfold ji;fun_prop)
  exact ((show Continuous (fun z => Jcoef *
    Complex.exp (((Real.log (2*π):ℂ)+w)*(2*Complex.I*z))) by fun_prop).mul h).continuousOn.mul (arc_c _ _)
theorem jc_d (w : ℂ) (a : ℝ) : DifferentiableOn ℂ (JF w) (innerD a) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.mul _ (arc_z _ hz.2)
  exact (show DifferentiableAt ℂ (fun v => Jcoef *
    Complex.exp (((Real.log (2*π):ℂ)+w)*(2*Complex.I*v))) z by fun_prop).mul
    (inv_dd (z:=z) (f:=ji) (by unfold ji;fun_prop))

theorem jc_w {z : ℂ} (hz : z.im ≤ 0) (w : ℂ) :
    DifferentiableAt ℂ (fun s => JF s z) w := by
  apply DifferentiableAt.mul _ ((arc_w hz _).comp w (f:=argC) (by unfold argC;fun_prop))
  fun_prop

theorem slow_jc {α : Type} {r : α → ℝ} {S : Set α} (w z : α → ℂ) {A : ℝ}
    (hw : ∀ p ∈ S, ‖w p‖ ≤ A) (hz : ∀ p ∈ S, z p ∈ down 4)
    (hr : ∀ p ∈ S, (z p).re = r p) :
    Slow r S (fun p => JF (w p) (z p)) := by
  have u (p : α) (hp : p ∈ S) : ‖z p‖ ≤ 4+|r p| := by
    have ⟨l,h⟩ := hz _ hp
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonpos h,hr _ hp];linarith
  let b := ‖(Real.log (2*π):ℂ)‖+A
  have he : Slow r S (fun p => Complex.exp (((Real.log (2*π):ℂ)+w p)*(2*Complex.I*z p))) := by
    apply slow_exp (A:=8*b) (B:=2*b)
    intro p hp
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,
      show 8*b+2*b*|r p|=b*(2*1*(4+|r p|)) by ring]
    exact mul_le_mul ((norm_add_le ..).trans (add_le_add le_rfl (hw _ hp)))
      (mul_le_mul_of_nonneg_left (u _ hp) (by norm_num)) (by positivity)
      (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw _ hp)))
  have hg : Slow r S (fun p => (Complex.Gamma (ji (z p)))⁻¹) := by
    apply slow_recip 1 (M:=9) (A:=9) (B:=2)
    · intro p hp;have ⟨l,h⟩ := hz _ hp;simp [ji];constructor <;> linarith
    · intro p hp;unfold ji;apply (norm_add_le ..).trans
      rw [norm_div,norm_one,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat]
      linarith [u p hp]
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0:ℂ) A).exists_bound_of_continuousOn
    (show Continuous argC by unfold argC;fun_prop).continuousOn
  obtain ⟨C,hC⟩ := arc_major (R:=R)
  exact (((slow_const Jcoef).mul he).mul hg).mul
    (slow_bdd (C:=C) (fun p hp => hC _ _ (hR _ (by simpa using hw p hp)) (hz _ hp).2))

end Spec

end Estimate
end MX19
