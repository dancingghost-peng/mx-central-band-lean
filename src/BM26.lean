import Old26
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
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

structure BM (f : Forms q) (M : ℕ) (C : ℝ) where
  xi : ℕ → ℕ → ℂ
  coeff : ∀ i ∈ f.I, ∀ d ∈ M.divisors,
    ‖xi i d‖ ≤ C*((M:ℝ)/d)^(7/64-1/2:ℝ)
variable {f : Forms q} {C : ℝ}
def BM.old (u : BM f M C) (R : ℕ) (hc : 0 ≤ C) : OldVector f R M C where
  xi i d := (Real.sqrt ((M:ℝ)/d):ℂ) * u.xi i d
  nn := hc
  bm i hi d hd := by
    have hM := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have hD := Nat.pos_of_mem_divisors hd
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (u.coeff i hi d hd) (Real.sqrt_nonneg _)).trans
    rw [mul_left_comm,Real.sqrt_eq_rpow,← Real.rpow_add (by positivity),
        show (1:ℝ)/2+(7/64-1/2)=7/64 by ring]

theorem bm_factor (u : BM f M C) (hc : 0 ≤ C) (i d : ℕ) (hd : d ∈ M.divisors) :
    oldCoeff q R M (u.old R hc).xi i d =
      ((Real.sqrt (ratio q R)*Real.sqrt d : ℝ):ℂ)*u.xi i d := by
  have hM := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hD := Nat.pos_of_mem_divisors hd
  change ((Real.sqrt (ratio q R)*d/Real.sqrt M:ℝ):ℂ) *
    ((Real.sqrt ((M:ℝ)/d):ℂ)*u.xi i d) = _
  rw [← mul_assoc,← Complex.ofReal_mul,Real.sqrt_div (by positivity)]
  congr 2
  field_simp
  rw [Real.sq_sqrt (by positivity)]

end Spec

end Estimate
end MX19
