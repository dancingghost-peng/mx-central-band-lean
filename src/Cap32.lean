import Realize31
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
namespace Modes31
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)
def height32 (i : ℕ) := indexD hol (a.k i) (a.ν i)
theorem cap32 {i : ℕ} (hl : a.live i) :
    i ∈ a.capSet (4*2^(a.height32 i)) := by
  unfold height32
  apply a.cap_mem.mpr
  refine ⟨hl,?_⟩
  cases hol
  · simp only [indexD,if_false,Bool.false_eq_true]
    have ht := shell_hi (Real.sqrt (a.ν i))
    rw [abs_of_nonneg (by positivity)] at ht
    have h0 : 0 ≤ (2:ℝ)^(boxJ (Real.sqrt (a.ν i))) := by positivity
    by_cases hn : 0 ≤ a.ν i
    · exact (Real.sq_sqrt hn).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _)
    · exact (le_of_not_ge hn).trans (sq_nonneg _)
  · simp only [indexD,if_true]
    have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a.k i-1)
    rw [pow_succ] at b
    exact_mod_cast (show a.k i ≤ 4*2^(Nat.log 2 (a.k i-1)) by omega)

theorem mode32 {i j n : ℕ} (hi : i ∈ a.capSet (4*2^j)) (hn : 0 < n) :
    ‖a.rho i n‖^2 ≤ 2 * (drWeight hol (a.k i) (a.ν i) *
      ‖(Real.sqrt n:ℂ)*a.dr i n‖^2) := by
  have hl := (a.cap_mem.mp hi).1
  obtain ⟨hp,hw,_⟩ := scales (a.in_band hi)
  have ha := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hdr : 0 < drBase hol := by unfold drBase;split <;> positivity
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdr).ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show (0:ℝ) < n by exact_mod_cast hn)).ne'
  have h := align (a.in_band hi) (a.rho i n) ((Real.sqrt n:ℂ)*a.dr i n) (by
    rw [rho,if_pos hl,dr];field_simp)
  rw [h,norm_mul,mul_pow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw.le]
  exact mul_le_mul_of_nonneg_right (factor_le _) (by positivity)

theorem column32 {C : ℝ} (d : a.D47 C (allowance 1)) {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ,
      ∑ i ∈ a.capSet (4*2^j), ‖a.rho i n‖^2 ≤ B*((2:ℝ)^j)^2 := by
  let K := |C|
  let R := ((n:ℝ)/2)^(1+allowance 1)/q
  have hr : 0 ≤ R := by unfold R;positivity
  have hk : 0 ≤ K := abs_nonneg _
  refine ⟨2*K*(16+R),by positivity,fun j => ?_⟩
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have m := a.restrict47 d (le_abs_self C) j {n} (fun _ => 1) (n/2) (by linarith)
    (fun i hi => by rw [mem_singleton.mp hi];constructor <;> linarith)
  simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at m
  apply (sum_le_sum (fun i hi => a.mode32 hi hn)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2)).trans
  change 2*(K*((4*2^j)^2+R)) ≤ _
  rw [← mul_assoc, mul_assoc (2*K), mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : 1 ≤ ((2:ℝ)^j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left h hr]
end Modes31
end Spec

end Estimate
end MX19
