import Equation26
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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
open scoped ComplexConjugate
def orderP (t : ℝ) : ℂ := 2*Complex.I*t
def pref (y t : ℝ) : ℂ :=
  (↑(Real.sqrt π):ℂ) * (((4*π*y:ℝ):ℂ)/2)^orderP t / Complex.Gamma (1/2+orderP t)
def angleP (t x : ℝ) : ℂ := (Real.sin x:ℂ)^(2*orderP t)

theorem gamma_P (t : ℝ) :
    ‖Complex.Gamma (1/2+orderP t)‖^2 = π / Real.cosh (2*(π*t)) := by
  let z := 1/2+orderP t
  have he : 1-z = conj z := by
    have eq : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    simp [z,orderP,eq];ring
  have h := Complex.Gamma_mul_Gamma_one_sub z
  have hs : Complex.sin (π*z) = Real.cosh (2*(π*t)) := by
    rw [show (π:ℂ)*z = π/2+ (↑(2*(π*t):ℝ):ℂ)*Complex.I by
      unfold z orderP;push_cast; ring,
      Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I]
    simp
  rw [he,Complex.Gamma_conj,Complex.mul_conj,hs] at h
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div]
  exact h

theorem norm_power {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re = 0) : ‖(x:ℂ)^z‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,hz,Real.rpow_zero]

theorem pref_sq (y t : ℝ) (hy : 0 < y) : ‖pref y t‖^2 = Real.cosh (2*(π*t)) := by
  have h : ‖(((4*π*y:ℝ):ℂ)/2)^orderP t‖ = 1 := by
    simpa using norm_power (x:=4*π*y/2) (by positivity) (z:=orderP t) (by simp [orderP])
  rw [pref,norm_div,norm_mul,h,mul_one,div_pow,gamma_P,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt Real.pi_pos.le]
  have := Real.cosh_pos (2*(π*t))
  field_simp

theorem angleP_norm (t x : ℝ) (l : 0 < x) (h : x < π) : ‖angleP t x‖ = 1 :=
  norm_power (Real.sin_pos_of_pos_of_lt_pi l h) (by simp [orderP])

def poissonOfIntegral (formula : ∀ y t : ℝ, 0 < y →
    besselJ (orderP t) (4*π*y) =
      pref y t / π * ∫ x in Set.Ioo (0:ℝ) π,
        (Real.cos (4*π*y*Real.cos x):ℂ)*angleP t x) : PoissonJ :=
  ⟨pref,angleP,angleP_norm,pref_sq,formula⟩
end Spec

end Estimate
end MX19
