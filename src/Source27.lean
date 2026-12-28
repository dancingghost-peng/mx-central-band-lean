import Final27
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
def densityM (f : ℝ → ℂ) (s : ℂ) (y : ℝ) := f y * Complex.exp (s*(Real.log y:ℂ)) / y
def momentM (f : ℝ → ℂ) (s : ℂ) := ∫ y in Set.Ioi (0:ℝ), densityM f s y

theorem exp_image : Real.exp '' Set.univ = Set.Ioi (0:ℝ) := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩;exact Real.exp_pos _
  · intro h;exact ⟨Real.log y,mem_univ _,Real.exp_log h⟩

theorem absolute_exp (f : ℝ → ℂ) (a : ℝ)
    (hi : IntegrableOn (densityM f a) (Set.Ioi 0)) :
    Integrable (tilt a (fun x => f (Real.exp x))) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_injective.injOn)
    (densityM f a)
  rw [exp_image,integrableOn_univ] at h
  apply (h.mp hi).congr
  filter_upwards with x
  rw [abs_of_pos (Real.exp_pos _),Complex.real_smul,densityM,Real.log_exp,tilt,
    Complex.ofReal_exp (a*x),Complex.ofReal_mul]
  have h0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  field_simp

theorem mellin_fourier (f : ℝ → ℂ) (a t : ℝ) :
    𝓕 (tilt a (fun x => f (Real.exp x))) t = momentM f (frequency a t) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_injective.injOn)
    (densityM f (frequency a t))
  rw [exp_image,setIntegral_univ] at h
  rw [momentM,h,Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (Real.exp_pos _),Complex.real_smul,densityM,Real.log_exp,
    Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,tilt,Complex.ofReal_exp (a*x),
    ← mul_assoc,← Complex.exp_add]
  have h0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [show ↑(2*π* -(x*t):ℝ)*Complex.I+↑(a*x:ℝ)=frequency a t*(x:ℂ) by
    unfold frequency;push_cast;ring]
  field_simp

structure ClassicalKernel (a : ℝ) (σ ev : ℂ) (f : ℝ → ℂ) (m : ℂ → ℂ) where
  ode : Radial σ ev f
  absolute : IntegrableOn (densityM f a) (Set.Ioi 0)
  bk313 : ∀ s : ℂ, s.re = a → momentM f s = m s

def ClassicalKernel.feed {a : ℝ} {σ ev : ℂ} {f : ℝ → ℂ} {m : ℂ → ℂ}
    (b : ClassicalKernel a σ ev f m) : RawKernel a σ ev f m where
  ode := b.ode
  int := absolute_exp _ _ b.absolute
  bk313 t := (mellin_fourier _ _ _).trans (b.bk313 _ (by simp [frequency]))

/-- Literal, single-kernel Mellin integrals in the absolutely convergent strip. -/
structure BK313 where
  maass : ∀ a : ℝ, 7/32 < a → a < 1/2 → ∀ sgn : ℤ, sgn=1 ∨ sgn= -1 →
    ∀ v : ℂ, |v.im| ≤ 7/64 →
    ClassicalKernel a (kernelSign sgn) (mult v) (waveKernel sgn v) (maassSymbol sgn v)
  hol : ∀ a : ℝ, 7/32 < a → a < 1/2 → ∀ k : ℕ, 2 ≤ k → Even k →
    ClassicalKernel a 1 (((k:ℂ)-1)^2) (holKernel k) (holSymbol k)

def BK313.feed {η : ℝ} (b : BK313) (he : 0 < η) : Formulae (delta η) := by
  have h := delta_pos he
  have u : delta η ≤ 1/64 := min_le_left ..
  have lo : 7/32 < abscissa (delta η) := by unfold abscissa;linarith
  have hi : abscissa (delta η) < 1/2 := by unfold abscissa;linarith
  exact ⟨fun sg hs v hv => (b.maass _ lo hi sg hs v hv).feed,
         fun k hk e => (b.hol _ lo hi k hk e).feed⟩

end Spec

end Estimate
end MX19
