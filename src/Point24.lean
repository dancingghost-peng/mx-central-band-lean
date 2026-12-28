import Dyad24
import Kernel24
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

variable {q P x X c L : ℕ} {G W : ℝ} (f : NewLevel q)

structure Primary (f : NewLevel q) (G W : ℝ) : Prop where
  g : 0 ≤ G
  w : 0 ≤ W
  weil : Weil q W
  small : L1 f.m ≤ G
  j : ∃ A, 0 ≤ A ∧ Jinput A ∧ Integrable (gauss f.T) ∧
    π*(2*A)*(∫ t, gauss f.T t) ≤ G
  diag : diagonalT f.T ≤ G

def invsq (n : ℕ) := 1/(n:ℝ)^2
theorem invsq_summable : Summable invsq := Real.summable_one_div_nat_pow.mpr (by decide)

variable {f} (h : Primary f G W)
include h

theorem smallK (hx : 0 < x) (hc : 0 < c) :
    ‖logKernel f.T (Real.log x+Real.log x-2*Real.log c)‖ ≤ ((x:ℝ)/c)^7 * G :=
  (kernel_small f.mg hx hc).trans (mul_le_mul_of_nonneg_left h.small (by positivity))

theorem near_term (hx : 0 < x) (hx' : x ≤ X)
    (hc : 0 < c) (hc' : c ≤ X^2) (hd : q ∣ c) :
    ‖term q x c (logKernel f.T)‖ ≤
      (c.gcd x:ℝ)/c * (W * tauMax X * Real.sqrt X * G) := by
  obtain ⟨A,hA,hj,hi,hm⟩ := h.j
  have hw := h.w
  have hg := h.g
  have ht : (c.divisors.card:ℝ) ≤ tauMax X := by
    have hX : 1 ≤ X := hx.trans_le hx'
    have hh : c ∈ range (X^4+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (hc'.trans (Nat.pow_le_pow_right hX (by decide))))
    exact_mod_cast (le_sup (f:=fun n : ℕ => n.divisors.card) hh).trans (Nat.le_add_left _ 1)
  have he := bridge (by exact_mod_cast hx : (0:ℝ)<x) (by exact_mod_cast hc : (0:ℝ)<c)
    hg ((kernel_uniform hj hA hi _).trans hm) (smallK h hx hc)
  rw [term,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.weil x c hx hc hd) (norm_nonneg _)) (by positivity)).trans
  apply le_trans (b:= W * tauMax X * (c.gcd x:ℝ) * (Real.sqrt X * G) / c)
  · rw [mul_right_comm (W * _) (Real.sqrt c)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (W * _ * _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht hw) (sqrt_gcd c hx)
      (by positivity) (by positivity)) (he.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast hx')) hg)) (by positivity) (by positivity)
  · exact le_of_eq (by ring)

theorem far_term (hx : 0 < x) (hx' : x ≤ X)
    (hc : 0 < c) (hc' : X^2 ≤ c) (hd : q ∣ c) :
    ‖term q x c (logKernel f.T)‖ ≤ (W*G)*invsq c := by
  have hw := h.w
  have hg := h.g
  have h₁ : Real.sqrt (c.gcd x:ℝ) ≤ Real.sqrt c :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_le_left x hc)
  have h₂ := far_scalar (show (0:ℝ) < x by positivity)
    (show (1:ℝ) ≤ c by exact_mod_cast hc)
    (by exact_mod_cast (Nat.pow_le_pow_left hx' 2).trans hc')
  have hk : ‖Klo q x c‖ ≤ W*c*c := by
    apply (h.weil x c hx hc hd).trans
    rw [mul_assoc (W * _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (tau_c hc) hw)
      (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)) (by positivity) (by positivity)).trans
    rw [Real.mul_self_sqrt (by positivity)]
  rw [term,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (mul_le_mul hk (smallK h hx hc)
    (norm_nonneg _) (by positivity)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ W*G by positivity))
  exact le_of_eq (by field_simp)

end Estimate
end MX19
