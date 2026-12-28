import Line29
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
def level29 (x t : ℝ) := (x-1/2)*Real.log (cap t)-expo t
def edge29 : ℝ := 3*(Nat.factorial 15 : ℝ)
def G29 := edge29 * Real.exp 9
theorem edge_pos : 0 < edge29 := by unfold edge29;positivity

theorem grid_price (n : ℕ) (z : ℂ) (h : z.re = 1/2+n) :
    ‖Complex.Gamma z‖ ≤ (3*(n.factorial:ℝ))*Real.exp (level29 z.re z.im) ∧
    ‖(Complex.Gamma z)⁻¹‖ ≤ (3:ℝ)^n * Real.exp (-level29 z.re z.im) := by
  induction n generalizing z with
  | zero =>
    have hz : z.re = 1/2 := by simpa using h
    simpa [level29,hz] using half_bounds z hz
  | succ n ih =>
    let w := z-1
    have hw : w.re = 1/2+n := by
      unfold w;push_cast at h;rw [Complex.sub_re,Complex.one_re];linarith
    have hn : w ≠ 0 := by
      intro h0;rw [h0,Complex.zero_re] at hw;linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have e : level29 z.re z.im = level29 w.re w.im + Real.log (cap w.im) := by
      unfold level29 w;rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
      ring
    have r : Complex.Gamma z = w*Complex.Gamma w := by
      rw [← Complex.Gamma_add_one _ hn,show w+1 = z from sub_add_cancel _ _]
    obtain ⟨a,b⟩ := step_bounds w n hw
    obtain ⟨c,d⟩ := ih w hw
    have p := cap_pos w.im
    rw [r,e,Real.exp_add,Real.exp_log p,neg_add,Real.exp_add,Real.exp_neg (Real.log _),
      Real.exp_log p,mul_inv_rev,norm_mul,norm_mul,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,pow_succ]
    constructor
    · exact (mul_le_mul a c (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    · exact (mul_le_mul d b (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem grid_uniform (n : ℕ) (hn : n ≤ 15) (z : ℂ) (h : z.re = 1/2+n) :
    ‖Complex.Gamma z‖ ≤ edge29*Real.exp (level29 z.re z.im) ∧
    ‖(Complex.Gamma z)⁻¹‖ ≤ edge29*Real.exp (-level29 z.re z.im) := by
  obtain ⟨a,b⟩ := grid_price n z h
  have h1 : (n.factorial:ℝ) ≤ (Nat.factorial 15:ℝ) := by exact_mod_cast Nat.factorial_le hn
  have h2 : (3:ℝ)^n ≤ edge29 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn).trans (by norm_num [edge29,Nat.factorial])
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (Real.exp_pos _).le),b.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)⟩

end Spec

end Estimate
end MX19
