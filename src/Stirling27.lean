import StripCost27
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

def kappa : ℝ := 79/8
def tau (v : ℝ) : ℂ := v - kappa*Complex.I
def topG (s : ℂ) (v : ℝ) := s/2+Complex.I*tau v
def botG (s : ℂ) (v : ℝ) := 1-s/2+Complex.I*tau v
def quotient (s : ℂ) (v : ℝ) :=
  Complex.Gamma (topG s v) * (Complex.Gamma (botG s v))⁻¹ *
    (Complex.cosh (π*tau v))⁻¹

structure Stirling (K : ℝ) : Prop where
  nn : 0 ≤ K
  upper : ∀ z : ℂ, z.re ∈ Set.Icc 6 15 →
    ‖Complex.Gamma z‖ ≤ K*cap z.im^(z.re-1/2)*Real.exp (-expo z.im)
  lower : ∀ z : ℂ, z.re ∈ Set.Icc 6 15 →
    ‖(Complex.Gamma z)⁻¹‖ ≤ K*cap z.im^(-(z.re-1/2))*Real.exp (expo z.im)
  hyp : ∀ v : ℝ, ‖(Complex.cosh (π*tau v))⁻¹‖ ≤ K*Real.exp (-(π*|v|))

theorem quotient_price {K : ℝ} (b : Stirling K) {s : ℂ} (hs : s.re ∈ Set.Icc (-7) 1) (v : ℝ) :
    ‖quotient s v‖ ≤ K^3*(2*cap v)^20 * cap s.im^(s.re-1) := by
  obtain ⟨hl,hh⟩ := hs
  have h := b.nn
  have rt : (topG s v).re = s.re/2+kappa := by simp [topG,tau]
  have rb : (botG s v).re = 1-s.re/2+kappa := by simp [botG,tau]
  have it : (topG s v).im = v+s.im/2 := by simp [topG,tau];ring
  have ib : (botG s v).im = v-s.im/2 := by simp [botG,tau];ring
  have u : (topG s v).re ∈ Set.Icc 6 15 := by rw [rt,kappa];constructor <;> linarith
  have l : (botG s v).re ∈ Set.Icc 6 15 := by rw [rb,kappa];constructor <;> linarith
  have a := cap_pos v
  have c := cap_pos (topG s v).im
  have d := cap_pos (botG s v).im
  have m := mul_le_mul (mul_le_mul (b.upper _ u) (b.lower _ l) (norm_nonneg _) (by positivity))
    (b.hyp v) (by positivity) (by positivity)
  rw [quotient,norm_mul,norm_mul]
  apply m.trans
  rw [it,ib]
  have cost := strip_powers (b:=(topG s v).re-1/2) (e:=(botG s v).re-1/2)
    (by linarith [u.1]) (by linarith [l.1]) (by rw [rt,rb,kappa];linarith) v s.im
  rw [show (topG s v).re-1/2-((botG s v).re-1/2) = s.re-1 by rw [rt,rb];ring] at cost
  have sw := cap_pos s.im
  have est := mul_le_mul_of_nonneg_left (mul_le_mul cost (strip_exps v s.im)
    (by positivity) (by positivity)) (show 0 ≤ K^3 by positivity)
  convert est using 1 <;> ring

end Spec

end Estimate
end MX19
