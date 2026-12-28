import Line31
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

variable {q c : ℕ}
def switch31 {n : ℕ} (h : n ∣ c) (u : Fib q c) : Fib n c :=
  ⟨⟨u.val.c,u.val.z,u.val.hc,by rw [u.property];exact h,
      u.val.low,u.val.high,u.val.unit⟩,u.property⟩
def allUnits31 (hq : q ∣ c) : Fib q c ≃ Fib 1 c where
  toFun := switch31 (one_dvd _)
  invFun := switch31 hq
  left_inv _ := rfl
  right_inv _ := rfl
theorem classic31 (hq : q ∣ c) (x y : ℕ) : classic q x y c = classic 1 x y c := by
  unfold classic
  exact Fintype.sum_equiv (allUnits31 hq) _ _ (fun _ => rfl)

/-- Classical Weil bound for ordinary Kloosterman sums, independent of the level. -/
def Weil31 : Prop := ∀ x y c : ℕ, 0 < x → 0 < y → 0 < c →
  ‖classic 1 x y c‖ ≤ c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd (x.gcd y) : ℝ)

theorem diagonal31 (w : Weil31) (x c : ℕ) (hx : 0 < x) (hc : 0 < c) (hq : q ∣ c) :
    ‖classic q x x c‖ ≤ 1 * c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd x : ℝ) := by
  rw [classic31 hq,one_mul]
  simpa only [Nat.gcd_self] using w x x c hx hx hc

theorem order_sq31 (e : ℝ) : (order e)^2 = (e:ℂ) := by
  unfold order;split
  next h => rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),
    Complex.ofReal_neg];ring
  next h => rw [← Complex.ofReal_pow,Real.sq_sqrt (by linarith)]

theorem spec31 (T e : ℝ) : hk T (order e) = (spectralTest T e:ℂ) := by
  rw [hk,div_pow,order_sq31,spectralTest]
  push_cast
  rw [neg_div]

/-- Entire test subclass in the domain of BK (3.14). -/
def Adm31 (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ (∀ z, h (-z) = h z) ∧
  ∃ C : ℝ, ∀ z : ℂ, |z.im| < 1 → ‖h z‖ * (1+‖z‖)^102 ≤ C

theorem test31 {T : ℝ} (ht : 1 ≤ T) : Adm31 (hk T) :=
  ⟨hk_analytic T,hk_even T,admFee*T^184,fun _ hz => hk_bound ht (by linarith)⟩

def mu31 (h : ℂ → ℂ) (u : ℝ) :=
  h u * (↑(u * Real.tanh (π*u)/(2*π^2):ℝ):ℂ)
def bessel31 (h : ℂ → ℂ) (y : ℝ) := ∫ u : ℝ, jPlus y u * mu31 h u

theorem density31 (T u : ℝ) : mu31 (hk T) u = (MX18.density T u:ℂ) := by
  rw [mu31,hk_real,MX18.density];push_cast;ring
theorem diag31 (T : ℝ) : (∫ u, mu31 (hk T) u) = (diagonalT T:ℂ) := by
  simp_rw [density31]
  rw [integral_complex_ofReal,diagonalT]
theorem kernel31 (T : ℝ) : bessel31 (hk T) = kernelT T := by
  funext y;unfold bessel31 kernelT;simp_rw [density31]



/-- Physical Eisenstein normalization prior to applying du/(2π).
Squarefree specialization of (3.6), with arbitrary common unit phase. -/
def rawLine31 (m : DivAt q) (u : ℝ) (x : ℕ) :=
  eisen q m u (if u=0 then 0 else (riemannZeta (1+2*Complex.I*u))⁻¹) x

theorem rawLine_eq31 (m : DivAt q) (u : ℝ) (x : ℕ) :
    rawLine31 m u x = (Real.sqrt (2*π):ℂ) * unitLine q m u x := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2*π)).ne'
  unfold rawLine31 unitLine recip eisen lead
  split <;> field_simp
  ring

def eTerm31 (w : DivAt q → ℝ → ℂ) (h : ℂ → ℂ) (m : DivAt q) (x y : ℕ) (u : ℝ) :=
  h u * (w m u * rawLine31 m u x) * star (w m u * rawLine31 m u y) / (2*π)

theorem eTerm31_eq {w : DivAt q → ℝ → ℂ} (hw : ∀ m u, ‖w m u‖ = 1)
    (T : ℝ) (m : DivAt q) (x y : ℕ) (u : ℝ) :
    eTerm31 w (hk T) m x y u = rankOne T (u^2) (unitLine q m u) x y := by
  have ht : ((Real.sqrt (2*π):ℂ))^2 = 2*π := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];push_cast;rfl
  have hn := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [eTerm31,phase_drop _ _ _ _ (hw m u),rawLine_eq31,rawLine_eq31,star_mul',
    show star (↑(Real.sqrt (2*π)):ℂ) = (↑(Real.sqrt (2*π)):ℂ) by simp,hk_real,rankOne,real_test]
  field_simp
  linear_combination (↑(testT T u) * unitLine q m u x * star (unitLine q m u y)) * ht

namespace Modes31
variable (a : Modes31 q false)
def e (i : ℕ) : ℝ := if a.live i then a.ν i else 0
theorem lower_e (i : ℕ) : -(7/64)^2 ≤ a.e i := by
  rw [e];split
  next h => exact a.admissible i h
  · norm_num

/-- Unprojected pointwise BK (3.14), for the full enumerated spectrum at q.
No choice of height, target shell, residual spectrum or large-sieve input. -/
def BK314 : Prop :=
  ∃ w : DivAt q → ℝ → ℂ, (∀ m u, ‖w m u‖ = 1) ∧
  ∀ h : ℂ → ℂ, Adm31 h → ∀ x y : ℕ, 0 < x → 0 < y →
    HasSum (fun i => h (order (a.e i)) * (a.rho i x * star (a.rho i y)))
      (((if x=y then ∫ u, mu31 h u else 0) +
        geometricSide q (classic 1) (bessel31 h) x y) -
       ∑ m : DivAt q, ∫ u, eTerm31 w h m x y u)

theorem tested31 (b : a.BK314) {T : ℝ} (ht : 1 ≤ T)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun i => rankOne T (a.e i) (a.rho i) x y)
      (((if x=y then diagonalT T else 0:ℝ):ℂ) + geometricSide q (classic q) (kernelT T) x y -
       ∑ m : DivAt q, ∫ u, rankOne T (u^2) (unitLine q m u) x y) := by
  obtain ⟨w,hw,h⟩ := b
  have d := h (hk T) (test31 ht) x y hx hy
  have eq : geometricSide q (classic 1) (kernelT T) x y =
      geometricSide q (classic q) (kernelT T) x y := by
    apply tsum_congr;intro c
    split
    next hv => rw [classic31 hv.2]
    · rfl
  simp_rw [spec31,diag31,kernel31,eq,eTerm31_eq hw] at d
  rw [apply_ite Complex.ofReal,Complex.ofReal_zero]
  exact d

end Modes31
end Spec

end Estimate
end MX19
