import Waves27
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

def indexD (hol : Bool) (k : ℕ) (ν : ℝ) : ℕ :=
  if hol then Nat.log 2 (k-1) else boxJ (Real.sqrt ν)

theorem imaginary {ν : ℝ} (h : -(7/64)^2 ≤ ν) : |(order ν).im| ≤ 7/64 := by
  unfold order
  split
  · simp only [Complex.I_mul_im,Complex.ofReal_re,abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_left (by norm_num)];linarith
  · norm_num

theorem order_height (ν : ℝ) :
    boxJ (Real.sqrt ν) = 0 ∨ ((2:ℝ)^boxJ (Real.sqrt ν))^2 ≤ ‖mult (order ν)‖ := by
  by_cases h : ν < 0
  · left;rw [Real.sqrt_eq_zero_of_nonpos h.le];simp [boxJ]
  by_cases b : boxJ (Real.sqrt ν) = 0
  · exact .inl b
  right
  apply (pow_le_pow_left₀ (by positivity) (shell_low _ b) 2).trans
  rw [mult,order,if_neg h,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_abs,mul_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact le_of_eq (by ring)

theorem weight_height {k : ℕ} (hk : 2 ≤ k) :
    ((2:ℝ)^Nat.log 2 (k-1))^2 ≤ ‖((k:ℂ)-1)^2‖ := by
  have he : (2:ℝ)^Nat.log 2 (k-1) ≤ ↑(k-1:ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  rw [norm_pow,show (k:ℂ)-1=↑(k-1:ℕ) by rw [Nat.cast_sub (by omega),Nat.cast_one],
    Complex.norm_natCast]
  exact pow_le_pow_left₀ (by positivity) he _

variable {N : ℕ} {p : Test} {χ : ℝ → ℂ} {d C U L E ε K B W : ℝ} {sgn : ℤ}

def Graded (a : Library N ε K B W) :=
  ∀ i : Disc N, ∀ k ∈ (a.level i).d.f.I,
    i.1 = indexD i.2.2 ((a.level i).d.k k) ((a.level i).d.ν k)

theorem Prepared.disc (b : Prepared p χ d C U L E) (a : Library N ε K B W)
    (grade : Graded a) (hs : sgn=1 ∨ sgn= -1) (t : ℝ) (i : Disc N) (k : ℕ)
    (hk : k ∈ (a.level i).d.f.I) : Wave U L E t i.1 (a.discTest χ sgn i t k) := by
  have h := (a.level i).d.params _ ((a.level i).d.inc hk)
  rw [grade i k hk,Library.discTest,transformD,indexD]
  split
  · rename_i e
    rw [if_pos e] at h
    exact b.holo h.1 h.2.1 t (.inr (weight_height h.1))
  · rename_i e
    rw [if_neg e] at h
    apply b.maass hs _ _ _ (imaginary h.1) _ (order_height _)
    split
    · simp
    · rcases (a.level i).sign k hk with a|a <;> simp [a]

end Spec

end Estimate
end MX19
