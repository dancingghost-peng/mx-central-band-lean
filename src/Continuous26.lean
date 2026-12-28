import Euler26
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

variable {N M : ℕ} {t K : ℝ}
def twist (t : ℝ) (n : ℕ) := (𝐞 (t*Real.log n/(2*π)):ℂ)
theorem twist_unit (t : ℝ) (n : ℕ) : ‖twist t n‖ = 1 := Circle.norm_coe _
def inner (N M : ℕ) (t : ℝ) (d c : ℕ) :=
  if c.Coprime (N/M) then (ArithmeticFunction.moebius (M/d):ℂ)*twist (-2*t) c else 0
theorem inner_bound (N M : ℕ) (t : ℝ) (d c : ℕ) : ‖inner N M t d c‖ ≤ 1 := by
  unfold inner
  split
  · rw [norm_mul,twist_unit,mul_one]; exact mob_bound _
  · simp

/-- z is the complete zeta reciprocal, with the density factor
1/sqrt(2*pi) assigned to each column. Unit global phases cancel. -/
def lead (N : ℕ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  twist t n * z * euler N (twist (-2*t))
def eisen (N M : ℕ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  lead N t z n / ((Real.sqrt N*Real.sqrt M:ℝ):ℂ) *
    ∑ d ∈ M.divisors, if d ∣ n then
       (d:ℂ) * ∑ c ∈ (n/d).divisors, inner N M t d c else 0
def eisData (N M : ℕ) (hn : 0 < N) (z : ℂ)
    (hz : ‖z‖ ≤ K*2^boxJ t) :
    Eisenstein M N (K*N.divisors.card*2^boxJ t) (eisen N M t z) where
  lead := lead N t z
  coeff _ := inner N M t
  first n _ := by
    rw [lead,norm_mul,norm_mul,twist_unit,one_mul]
    apply (mul_le_mul hz (euler_bound hn (z:=twist (-2*t))
      (fun p _ => (twist_unit _ _).le)) (by positivity) ((norm_nonneg _).trans hz)).trans
    exact le_of_eq (by ring)
  unit _ := inner_bound N M t
  expansion _ _ := rfl

theorem zeta_height {z : ℂ} (h : ‖z‖ ≤ K/2*(1+|t|)) (hk : 0 ≤ K) :
    ‖z‖ ≤ K*2^boxJ t := by
  have hu := shell_hi t
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  have hv : 1 ≤ (2:ℝ)^boxJ t := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left
    (show 1+|t| ≤ 2*2^boxJ t by linarith) hk]

end Spec

end Estimate
end MX19
