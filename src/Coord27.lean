import Small27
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
def coordM (z : ℂ) := 1+4*(π:ℂ)*Complex.I*z
def symbolM (T : ℝ) (z : ℂ) := 2*mell T (coordM z)
def chargeM (K : ℝ) := 2*priceM K*4^184*lineFee
def physical (T : ℝ) (s : ℂ) (y : ℝ) :=
  kernelT T y * Complex.exp (s * (Real.log y:ℂ)) / y

theorem log_to_line (T : ℝ) (s : ℂ) :
    2*(∫ y in Set.Ioi (0:ℝ), physical T s y) =
      ∫ x : ℝ, logKernel T x * Complex.exp (s*x/2) := by
  let g := fun x : ℝ => Real.exp (x/2)
  have hd : ∀ x, HasDerivAt g (g x/2) x := by
    intro x
    simpa [g,div_eq_mul_inv] using ((hasDerivAt_id' x).div_const 2).exp
  have hi : InjOn g Set.univ := by
    intro x _ y _ e
    linarith [Real.exp_injective e]
  have he : g '' Set.univ = Set.Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩;exact Real.exp_pos _
    · intro h
      exact ⟨2*Real.log y,mem_univ _,by simp [g,Real.exp_log (show 0 < y from h)]⟩
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hi (physical T s)
  rw [he,setIntegral_univ] at h
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hn : (g x:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [abs_of_pos (by unfold g;positivity : 0 < g x/2),Complex.real_smul,physical,
    show Real.log (g x) = x/2 from Real.log_exp _,logKernel,Complex.ofReal_div,
    Complex.ofReal_div,Complex.ofReal_ofNat,← mul_div_assoc s (x:ℂ)]
  change 2 * ((↑(g x)/2)*(kernelT T (g x)*_ / ↑(g x))) = kernelT T (g x)*_
  field_simp

theorem coords (t y : ℝ) :
    coordM (t+(y:ℂ)*Complex.I) = (↑(1-4*π*y:ℝ):ℂ)+↑(4*π*t:ℝ)*Complex.I := by
  unfold coordM;push_cast;linear_combination (4*(π:ℂ)*y)*Complex.I_sq

theorem same_row (T : ℝ) (ha : ∀ s : ℂ, s.re = -7 →
    mell T s = ∫ y in Set.Ioi (0:ℝ), physical T s y) :
    MX18.row (symbolM T) MX18.height = 𝓕⁻ (damp (logKernel T)) := by
  funext t
  have h : (1-4*π*MX18.height) = -7 := by
    rw [MX18.height];field_simp;ring
  rw [MX18.row,symbolM,coords,h,ha _ (by simp),log_to_line,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,damp,Complex.ofReal_exp,
    ← mul_assoc,← Complex.exp_add,mul_comm (logKernel T x)]
  push_cast
  congr 2
  ring

end Spec

end Estimate
end MX19
