import Gamma28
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

open scoped Topology
def plusV (z : ℂ) := 1/2+Complex.I*z
def minusV (z : ℂ) := 1/2-Complex.I*z
def reg (z : ℂ) := Complex.Gamma (plusV z + 41) * Complex.Gamma (minusV z + 41) / π * z
def heatW (T : ℝ) (z : ℂ) := Complex.exp (-((z / (T:ℂ))^2))
def baseW (T : ℝ) (z : ℂ) := heatW T z * reg z
def zone (z : ℂ) := |z.im| ≤ 10
theorem recG (w : ℂ) (n : ℕ) :
    (Complex.Gamma w)⁻¹ = (∏ j ∈ range n, (w+j))*(Complex.Gamma (w+n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih,Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (w+n),
      prod_range_succ,Nat.cast_succ,← add_assoc,← mul_assoc]

theorem cleared (z : ℂ) :
    Complex.cosh (π*z)/π = (∏ j ∈ range 41, (z^2+((j:ℂ)+1/2)^2)) *
      ((Complex.Gamma (plusV z + 41))⁻¹*(Complex.Gamma (minusV z + 41))⁻¹) := by
  have h := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub (plusV z))
  rw [show 1-plusV z = minusV z by unfold plusV minusV;ring,
    show Complex.sin (π*plusV z) = Complex.cosh (π*z) by
      rw [show (π:ℂ)*plusV z = π/2+π*z*Complex.I by unfold plusV;ring,
        Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I]
      ring,mul_inv,inv_div,recG _ 41,recG (minusV z) 41] at h
  rw [← h,mul_mul_mul_comm (∏ j ∈ range 41, (plusV z+(j:ℂ))) _ (∏ j ∈ range 41, (minusV z+(j:ℂ))),
    ← prod_mul_distrib]
  norm_num only [Nat.cast_ofNat]
  congr 1
  apply prod_congr rfl
  intro j _
  unfold plusV minusV
  linear_combination -(z^2)*Complex.I_sq

theorem reg_args {z : ℂ} (h : zone z) :
    (plusV z+41).re ∈ Set.Icc 30 52 ∧ (minusV z+41).re ∈ Set.Icc 30 52 := by
  have := abs_le.mp h
  norm_num [plusV,minusV];constructor <;> constructor <;> linarith

theorem unravel {z : ℂ} (h : zone z) (hz : Complex.cosh (π*z) ≠ 0) (T : ℝ) :
    baseW T z = (Complex.cosh (π*z))⁻¹ * (hk T z*z) := by
  obtain ⟨a,b⟩ := reg_args h
  have ha := Complex.Gamma_ne_zero_of_re_pos (show 0 < (plusV z+41).re by linarith [a.1])
  have hb := Complex.Gamma_ne_zero_of_re_pos (show 0 < (minusV z+41).re by linarith [b.1])
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc := cleared z
  field_simp at hc
  rw [← div_eq_inv_mul,eq_div_iff hz]
  unfold baseW heatW hk reg
  field_simp
  rw [mul_comm (π:ℂ) z] at hc
  linear_combination z * hc

theorem reg_diff {z : ℂ} (h : zone z) : DifferentiableAt ℂ reg z := by
  obtain ⟨a,b⟩ := reg_args h
  have e := gamma_diff (show 0 < (plusV z+41).re by linarith [a.1])
  have d := gamma_diff (show 0 < (minusV z+41).re by linarith [b.1])
  unfold reg
  apply DifferentiableAt.mul _ (differentiableAt_id)
  exact ((e.comp z (f:=fun w => plusV w + 41) (by unfold plusV;fun_prop)).mul
    (d.comp z (f:=fun w => minusV w + 41) (by unfold minusV;fun_prop))).div_const _

theorem base_diff {z : ℂ} (h : zone z) (T : ℝ) : DifferentiableAt ℂ (baseW T) z :=
  (show DifferentiableAt ℂ (heatW T) z by unfold heatW;fun_prop).mul (reg_diff h)

end Spec

end Estimate
end MX19
