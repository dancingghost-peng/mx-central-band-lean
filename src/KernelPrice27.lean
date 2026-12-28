import Ratio27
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

def scalar (sgn : ℤ) (s v : ℂ) := if sgn=1 then Complex.cos (π*s/2) else Complex.cosh (π*v)
def powerPi (s : ℂ) : ℂ := ((↑(2*π:ℝ)):ℂ)^(-s)
def maassSymbol (sgn : ℤ) (v s : ℂ) :=
  powerPi s * Complex.Gamma (s/2+Complex.I*v)*Complex.Gamma (s/2-Complex.I*v)*scalar sgn s v
def holSymbol (k : ℕ) (s : ℂ) :=
  Complex.I^k * powerPi s * π * Complex.Gamma ((s+k-1)/2)/Complex.Gamma ((1+k-s)/2)

theorem powerPi_le {s : ℂ} (h : 0 ≤ s.re) : ‖powerPi s‖ ≤ 1 := by
  rw [powerPi,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by have := Real.two_le_pi;linarith) (by linarith)

variable {d C : ℝ} {s v : ℂ}
theorem maass_price (r : Ratio d C) (hd : 0 < d) (hu : d ≤ 1/64)
    (hs : s.re = 7/32+2*d) (hv : |v.im| ≤ 7/64) (sgn : ℤ) :
    ‖maassSymbol sgn v s‖ ≤ C^2*π := by
  have pm : d ≤ (s/2+Complex.I*v).re ∧ (s/2+Complex.I*v).re ≤ 1/2-d := by
    rw [abs_le] at hv
    simp only [Complex.add_re,Complex.div_ofNat_re,Complex.I_mul_re]
    constructor <;> linarith
  have mm : d ≤ (s/2-Complex.I*v).re ∧ (s/2-Complex.I*v).re ≤ 1/2-d := by
    rw [abs_le] at hv
    simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.I_mul_re]
    constructor <;> linarith
  have l := gamma_price r hd pm.1 pm.2
  have h := gamma_price r hd mm.1 mm.2
  have p := powerPi_le (s:=s) (by linarith)
  rw [maassSymbol,norm_mul,norm_mul,norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (norm_nonneg _) p (n:=2)) (sq_nonneg _)) (sq_nonneg _)) (scalar_price s v sgn)
    (sq_nonneg _) (by positivity))
  rw [sq (C^2*π)]
  apply le_trans _ (mul_le_mul l h (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem hol_price (r : Ratio d C) (_hc : 0 ≤ C) (hd : 0 < d) (hu : d ≤ 1/64)
    (hs : s.re = 7/32+2*d) {k : ℕ} (hk : 2 ≤ k) :
    ‖holSymbol k s‖ ≤ π*C := by
  let z := (s+k-1)/2
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have b := r z (1-s.re) (by simp [z];linarith) (by linarith) (by linarith)
  have e : (1+(k:ℂ)-s)/2 = star (z+↑(1-s.re)) := by
    apply Complex.ext <;> simp [z];ring
  rw [holSymbol,norm_div,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,e,Complex.star_def,
    Complex.Gamma_conj,Complex.norm_conj]
  have hp : 0 < ‖Complex.Gamma (z+↑(1-s.re))‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [z];linarith))
  rw [div_le_iff₀ hp,mul_assoc π]
  exact mul_le_mul (mul_le_of_le_one_left Real.pi_pos.le (powerPi_le (by linarith))) b
    (norm_nonneg _) Real.pi_pos.le

end Spec

end Estimate
end MX19
