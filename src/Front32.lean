import Sum32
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
theorem rapid32 {h : ℂ → ℂ} (hh : Adm31 h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, -(7/64)^2 ≤ u →
    ‖h (order u)‖ * ((2:ℝ)^boxJ (Real.sqrt u))^2 ≤ A*(1/4:ℝ)^boxJ (Real.sqrt u) := by
  obtain ⟨C,hC⟩ := hh.2.2
  refine ⟨16*|C|,by positivity,fun u hu => ?_⟩
  have b := (hC (order u) (by linarith [imaginary hu])).trans (le_abs_self _)
  have eq : Real.sqrt u ≤ ‖order u‖ := by
    unfold order;split
    next hn => rw [Real.sqrt_eq_zero_of_nonpos hn.le];exact norm_nonneg _
    · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have g : (2:ℝ)^boxJ (Real.sqrt u) ≤ 2*(1+‖order u‖) := by
    by_cases e : boxJ (Real.sqrt u) = 0
    · rw [e,pow_zero];linarith [norm_nonneg (order u)]
    have he := shell_low _ e
    rw [abs_of_nonneg (by positivity)] at he
    linarith
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show (4:ℝ)^boxJ (Real.sqrt u) = ((2:ℝ)^boxJ (Real.sqrt u))^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,
    mul_assoc,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤16))
  rw [mul_left_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) g (2+2)).trans
  rw [mul_pow,show (2:ℝ)^(2+2:ℕ) = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)


namespace Modes31
variable {q : ℕ} (a : Modes31 q false)

def Pos32 : Prop :=
  ∃ w : DivAt q → ℝ → ℂ, (∀ m u, ‖w m u‖ = 1) ∧
  ∀ h : ℂ → ℂ, Adm31 h → ∀ x y : ℕ, 0 < x → 0 < y →
    Truncated32 (fun i => h (order (a.e i)) * (a.rho i x * star (a.rho i y)))
      (((if x=y then ∫ u, mu31 h u else 0) +
        geometricSide q (classic 1) (bessel31 h) x y) -
       ∑ m : DivAt q, ∫ u, eTerm31 w h m x y u)


theorem forward_abs32 {C : ℝ} (d : a.D47 C (allowance 1))
    {h : ℂ → ℂ} (hh : Adm31 h) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Summable fun i => ‖h (order (a.e i)) * (a.rho i x * star (a.rho i y))‖ := by
  obtain ⟨A,hA,b⟩ := rapid32 hh
  apply a.paired32 d hx hy _ hA
  intro i hi
  simp only [height32,indexD,Bool.false_eq_true,if_false,e,if_pos hi]
  exact b _ (a.admissible i hi)

theorem from_pos32 {C : ℝ} (d : a.D47 C (allowance 1)) (f : a.Pos32) : a.BK314 := by
  obtain ⟨w,hw,g⟩ := f
  exact ⟨w,hw,fun h hh x y hx hy =>
    restore32 (g h hh x y hx hy) (a.forward_abs32 d hh hx hy)⟩
end Modes31
end Spec

end Estimate
end MX19
