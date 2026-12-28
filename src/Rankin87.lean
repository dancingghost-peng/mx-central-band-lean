import Dense87
import Smooth76
import Mathlib.NumberTheory.EulerProduct.Basic
open Finset Filter Real
noncomputable section
namespace MX87
open MX MX75
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {s C : ℝ} {p Y N : ℕ}

theorem tilt (hu : s ≤ 1/4) (hp : p.Prime) :
    1/5 ≤ 1-rho (-s) p := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (0:ℝ)<p := by linarith
  have hl : 1/2 ≤ log p := by
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at he
    linarith [log_le_log (by norm_num) h1]
  have he : 5/4 ≤ exp ((1-s)*log p) := by
    nlinarith [Real.add_one_le_exp ((1-s)*log p)]
  rw [sub_mul,one_mul,exp_sub,exp_log h2] at he
  rw [le_div_iff₀ (exp_pos _)] at he
  change 1/5 ≤ 1-exp (- -s*log p)/p
  rw [neg_neg]
  field_simp
  linarith

theorem comparison (hs : 0 ≤ s) (hu : s ≤ 1/4) (hp : p.Prime)
    (ht : s*log p ≤ C) :
    (1-rho (-s) p)⁻¹ ≤ exp (5*exp C*s*(log p/p)) * (1-1/(p:ℝ))⁻¹ := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (0:ℝ) < p := by linarith
  have hl := log_pos h1
  have h₀ := tilt hu hp
  have h₁ : 0 < 1-rho (-s) p := by linarith
  have h₂ : exp (s*log p)-1 ≤ exp C*(s*log p) := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*log p))) (exp_pos (s*log p)).le
    rw [←exp_add,neg_add_cancel,exp_zero] at he
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (by positivity : 0 ≤ s*log p)]
  have h₃ : rho (-s) p - 1/(p:ℝ) ≤ exp C*s*(log p/p) := by
    change exp (- -s*log p)/p-1/(p:ℝ) ≤ _
    rw [neg_neg,←sub_div,←mul_div_assoc,mul_assoc]
    exact div_le_div_of_nonneg_right h₂ h2.le
  rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ h₁ (factor_pos hp),one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h₁.le)
  have hw := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 5*exp C*s*(log p/p) by positivity)
  linarith only [hw,h₃]

def rcost (C : ℝ) := exp (10*exp C*C) * exp 4

theorem rankin (hy : 1<Y) (hs : 0 ≤ s) (hu : s ≤ 1/4) (hc : s*log Y ≤ C) (N : ℕ) :
    ∑ n ∈ MX76.smooth Y N, rho (-s) n ≤ rcost C * (1+log Y) := by
  have ht {p : ℕ} (hp : p.Prime) : ‖rho (-s) p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (rho_nn ..)]
    linarith [tilt hu hp]
  have hf := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=rho (-s)) (fun {_} hp => ht hp) (Y+1)).2
  let F := (MX76.smooth Y N).attach
  let g : {n // n ∈ MX76.smooth Y N} → (Y+1).smoothNumbers :=
    fun n => ⟨n.1,(mem_filter.mp n.2).2⟩
  have hh := (hf.summable.sum_le_tsum (F.image g) (fun n _ => rho_nn ..)).trans_eq hf.tsum_eq
  rw [sum_image (show Set.InjOn g ↑F from fun _ _ _ _ h =>
    Subtype.ext (congrArg (fun n : (Y+1).smoothNumbers => (n:ℕ)) h))] at hh
  rw [←Finset.sum_attach (MX76.smooth Y N) (rho (-s))]
  refine hh.trans ?_
  have hp (p : ℕ) (h : p ∈ (Y+1).primesBelow) : p.Prime ∧ p ≤ Y :=
    ⟨(Nat.mem_primesBelow.mp h).2,Nat.le_of_lt_succ (Nat.mem_primesBelow.mp h).1⟩
  have hcf (p : ℕ) (h : p ∈ (Y+1).primesBelow) : s*log p ≤ C := by
    obtain ⟨a,b⟩ := hp p h
    have h0 := a.pos
    exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (by exact_mod_cast b : (p:ℝ) ≤ Y)) hs).trans hc
  apply (prod_le_prod (fun p h => inv_nonneg.mpr (by linarith [tilt hu (hp p h).1]))
    (fun p h => comparison hs hu (hp p h).1 (hcf p h))).trans
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum,rcost,mul_assoc (exp _) (exp 4)]
  apply mul_le_mul _ (MX75.upper_mass hy)
    (prod_nonneg fun p h => (inv_pos.mpr (factor_pos (hp p h).1)).le) (exp_pos _).le
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (MX75.log_weight (by omega : 0 < Y) hp)
    (by positivity : 0 ≤ 5*exp C*s)).trans
  linarith [mul_le_mul_of_nonneg_left hc (exp_pos C).le]

theorem tail (hy : 1<Y) (hs : 0 ≤ s) (hu : s ≤ 1/4) (hc : s*log Y ≤ C)
    (N D : ℕ) (hD : 0<D) :
    (∑ n ∈ (MX76.smooth Y N).filter (D < ·), 1/(n:ℝ)) ≤
      exp (-s*log D)* (rcost C*(1+log Y)) := by
  let S := (MX76.smooth Y N).filter (D < ·)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rankin hy hs hu hc N) (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ MX76.smooth Y N from filter_subset _ _) (fun n _ _ => rho_nn (-s) n)) (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have h := (mem_filter.mp hn).2
  have hl := log_le_log (by positivity) (by exact_mod_cast h.le : (D:ℝ) ≤ n)
  change 1/(n:ℝ) ≤ exp _ * (exp (- -s*log n)/n)
  rw [neg_neg,←mul_div_assoc,←exp_add]
  exact div_le_div_of_nonneg_right (one_le_exp_iff.mpr (by nlinarith)) (by positivity)
end MX87
#print axioms MX87.tail
