import Analytic28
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
variable {α : Type} {r : α → ℝ} {S : Set α} {f g : α → ℂ}
def Slow (r : α → ℝ) (S : Set α) (f : α → ℂ) :=
  ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ z ∈ S, ‖f z‖ ≤ C*Real.exp (b*|r z|)
theorem slow_bdd {C : ℝ} (hf : ∀ z ∈ S, ‖f z‖ ≤ C) : Slow r S f :=
  ⟨max 0 C,0,le_max_left ..,le_rfl,fun z hz => by
    simp only [zero_mul,Real.exp_zero,mul_one];exact (hf z hz).trans (le_max_right ..)⟩
theorem slow_const (c : ℂ) : Slow r S (fun _ => c) :=
  slow_bdd (C:=‖c‖) fun _ _ => le_rfl
theorem Slow.mul (hf : Slow r S f) (hg : Slow r S g) :
    Slow r S (fun z => f z*g z) := by
  obtain ⟨C,b,hC,hb,u⟩ := hf
  obtain ⟨K,d,hK,hd,v⟩ := hg
  refine ⟨C*K,b+d,by positivity,by positivity,fun z hz => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm C K]
  exact mul_le_mul (u z hz) (v z hz) (norm_nonneg _) (by positivity)
theorem Slow.pow (hf : Slow r S f) (n : ℕ) : Slow r S (fun z => f z^n) := by
  induction n with
  | zero => simpa using (slow_const (r:=r) (S:=S) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf
theorem Slow.add (hf : Slow r S f) (hg : Slow r S g) :
    Slow r S (fun z => f z+g z) := by
  obtain ⟨C,b,hC,hb,u⟩ := hf
  obtain ⟨K,d,hK,hd,v⟩ := hg
  refine ⟨C+K,max b d,by positivity,by positivity,fun z hz => ?_⟩
  rw [add_mul]
  apply (norm_add_le ..).trans
  exact add_le_add ((u z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))) hC))
    ((v z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))) hK))
theorem Slow.prod (n : ℕ) (u : ℕ → α → ℂ) (h : ∀ j, Slow r S (u j)) :
    Slow r S (fun z => ∏ j ∈ range n, u j z) := by
  induction n with
  | zero => simpa using (slow_const (r:=r) (S:=S) 1)
  | succ n ih => simpa only [prod_range_succ] using ih.mul (h n)

theorem slow_exp {A B : ℝ} (h : ∀ z ∈ S, (f z).re ≤ A+B*|r z|) :
    Slow r S (fun z => Complex.exp (f z)) := by
  refine ⟨Real.exp A,|B|,by positivity,by positivity,fun z hz => ?_⟩
  rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  exact (h z hz).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
theorem slow_linear {A B : ℝ} (h : ∀ z ∈ S, ‖f z‖ ≤ A+B*|r z|) : Slow r S f := by
  refine ⟨Real.exp A,|B|,by positivity,by positivity,fun z hz => ?_⟩
  rw [← Real.exp_add]
  apply (h z hz).trans
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))).trans
    (by linarith [Real.add_one_le_exp (A+|B| *|r z|)])

end Spec

end Estimate
end MX19
