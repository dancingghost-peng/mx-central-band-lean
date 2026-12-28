import Rankin44
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
def tauPower44 (n : ℕ) := (n.divisors.card:ℂ)^25

theorem tauNorm44 (n : ℕ) : ‖tauPower44 n‖ = (n.divisors.card:ℝ)^25 := by
  rw [tauPower44,norm_pow,Complex.norm_natCast]

theorem tauSum44 : absolute44 tauPower44 := by
  intro σ h
  let δ := (σ-1)/2
  have d : 0 < δ := by unfold δ; linarith
  have b : 1 < σ-δ := by unfold δ;linarith
  obtain ⟨C,u,l⟩ := tau44 d
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((Real.summable_one_div_nat_rpow.mpr b).mul_left C)
  intro n
  by_cases hn : n = 0
  · simp [hn,tauPower44]; positivity
  rw [tauNorm44, Real.rpow_sub (by positivity),one_div,inv_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (l n hn) (by positivity)

theorem shellSize44 (hp : p.Prime) (_hm : 0 < m) :
    ((shell41 m).card:ℝ) ≤ ‖tauPower44 (p^m)‖ := by
  have h : (p^m).divisors.card = m+1 := by
    rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  rw [tauNorm44,h]
  have r := Finset.card_le_univ (shell41 m)
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Index41 = 25 by decide] at r
  exact_mod_cast r

def divisor44 : Divisor44 where
  d := tauPower44
  mult := by
    constructor
    · simp [tauPower44]
    intro m n t
    simp [tauPower44,t.card_divisors_mul,mul_pow]
  abs := tauSum44
  size hp hm := shellSize44 hp hm

end Spec
end Estimate
end MX19
