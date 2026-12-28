import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Setup
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Compact smooth input in the logarithmic coordinate u = log x. -/
structure Test where
  f : ℝ → ℂ
  sm : ContDiff ℝ ∞ f
  cp : HasCompactSupport f

namespace Test
def down (p : Test) : Test where
  f u := (Real.exp (-u):ℂ) * p.f u
  sm := by have := p.sm; have hcast : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff; fun_prop
  cp := p.cp.mul_left (f:=fun u => (Real.exp (-u):ℂ))

def diff (p : Test) : Test :=
  ⟨deriv p.f,(contDiff_infty_iff_deriv.mp p.sm).2,p.cp.deriv⟩

def twist (p : Test) (s : ℝ) : Test where
  f u := (𝐞 (s * Real.exp u) : ℂ) * p.f u
  sm := by
    have h := p.sm
    simp only [Real.fourierChar_apply]
    have hcast : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff; fun_prop
  cp := p.cp.mul_left (f:=fun u => (𝐞 (s * Real.exp u) : ℂ))

def sch (p : Test) : 𝓢(ℝ, ℂ) := p.cp.toSchwartzMap p.sm
def wave (p : Test) (s : ℝ) := 𝓕 (p.twist s).f
def mass (p : Test) := ∫ u, ‖p.f u‖^2

theorem int (p : Test) : Integrable p.f := p.sch.integrable
theorem wave_smooth (p : Test) (s : ℝ) : Continuous (p.wave s) :=
  (𝓕 (p.twist s).sch).continuous
theorem wave_L2 (p : Test) (s : ℝ) : Integrable (fun u => ‖p.wave s u‖^2) :=
  ((𝓕 (p.twist s).sch).memLp (↑(2:ℕ)) volume).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

theorem energy (p : Test) (s : ℝ) : ∫ w, ‖p.wave s w‖^2 = p.mass := by
  apply (SchwartzMap.integral_norm_sq_fourier (p.twist s).sch).trans
  change (∫ u, ‖(𝐞 (s * Real.exp u) : ℂ) * p.f u‖^2) = _
  simp only [norm_mul,Circle.norm_coe,one_mul,mass]

def κ : ℂ := 2 * π * Complex.I
theorem twist_diff (p : Test) (s : ℝ) :
    deriv (p.down.twist s).f =
      fun u => (p.down.diff.twist s).f u + (κ * s) * (p.twist s).f u := by
  funext u
  have he := (Real.hasDerivAt_fourierChar (s * Real.exp u)).scomp u
    ((Real.hasDerivAt_exp u).const_mul s)
  have hp := (p.down.sm.differentiable (by simp) u).hasDerivAt
  refine (he.mul hp).deriv.trans ?_
  change _ + _ = (𝐞 (s * Real.exp u) : ℂ) * deriv p.down.f u +
    (κ * s) * ((𝐞 (s * Real.exp u) : ℂ) * p.f u)
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_mul]
  rw [show p.down.f u = (Real.exp (-u):ℂ)*p.f u from rfl]
  have hu : (Real.exp u:ℂ) * (Real.exp (-u):ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  unfold κ
  change _ = _
  linear_combination (2 * (π:ℂ) * Complex.I * s * (𝐞 (s * Real.exp u) : ℂ) * p.f u) * hu

theorem ft_add (g h : ℝ → ℂ) (a : ℂ) (hg : Integrable g) (hh : Integrable h) (w : ℝ) :
    𝓕 (fun u => g u + a*h u) w = 𝓕 g w + a * 𝓕 h w := by
  simp only [Real.fourier_eq,← integral_const_mul]
  rw [← integral_add ((Real.fourierIntegral_convergent_iff w).mpr hg)
    (((Real.fourierIntegral_convergent_iff w).mpr hh).const_mul a)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Circle.smul_def,smul_eq_mul]
  ring

theorem shift (p : Test) (s w : ℝ) :
    κ * s * p.wave s w = κ * w * p.down.wave s w - p.down.diff.wave s w := by
  have he := congrFun (Real.fourier_deriv (p.down.twist s).int
    ((p.down.twist s).sm.differentiable (by simp)) (p.down.twist s).diff.int) w
  rw [twist_diff,ft_add _ _ _ (p.down.diff.twist s).int (p.twist s).int] at he
  exact eq_sub_of_add_eq' he

theorem shift_norm (p : Test) (s w : ℝ) :
    |s| * ‖p.wave s w‖ ≤
      (1+|w|) * (‖p.down.wave s w‖ + ‖p.down.diff.wave s w‖) := by
  have hk : 1 ≤ ‖κ‖ := by
    simp [κ,abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  have h := (congrArg norm (p.shift s w)).le.trans (norm_sub_le _ _)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖κ‖)
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hk) (norm_nonneg (p.down.diff.wave s w)),
    mul_nonneg (norm_nonneg κ) (norm_nonneg (p.down.wave s w)),
    mul_nonneg (mul_nonneg (norm_nonneg κ) (abs_nonneg w)) (norm_nonneg (p.down.diff.wave s w))]
end Test
end MX18
