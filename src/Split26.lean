import Literature25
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

-- Index 0 is kept for n=1. Indices i+1 denote 2^i < n ≤ 2^(i+1).
def index (n : ℕ) := if n = 1 then 0 else Nat.log 2 (n-1)+1
def groups (X : ℕ) := range (Nat.log 2 X+2)
def seg (s : Finset ℕ) (i : ℕ) := s.filter (fun n => index n = i)
def bottom (i : ℕ) : ℝ := 2^i / 2
theorem seg_range {s : Finset ℕ} (ps : ∀ n ∈ s, 0 < n)
    {i n : ℕ} (h : n ∈ seg s i) :
    1/2 ≤ bottom i ∧ bottom i < n ∧ (n:ℝ) ≤ 2*bottom i := by
  obtain ⟨hn,rfl⟩ := mem_filter.mp h
  have hp := ps n hn
  have b : 1/2 ≤ bottom (index n) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)
  refine ⟨b,?_⟩
  by_cases e : n = 1
  · subst n; norm_num [index,bottom]
  rw [bottom,index,if_neg e,pow_succ,mul_div_cancel_right₀ _ (by norm_num)]
  have lo := Nat.pow_log_le_self 2 (show n-1 ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
  rw [pow_succ'] at hi
  constructor
  · exact_mod_cast (show 2^Nat.log 2 (n-1) < n by omega)
  · exact_mod_cast (show n ≤ 2*2^Nat.log 2 (n-1) by omega)

theorem partition {X : ℕ} {s : Finset ℕ} (hs : s.sup id ≤ X) {α : Type}
    [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ groups X, ∑ n ∈ seg s i, f n = ∑ n ∈ s, f n := by
  simp only [seg,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have h : n ≤ X := (le_sup (f:=id) hn).trans hs
  have h₁ := Nat.log_mono_right (b:=2) (show n-1 ≤ X by omega)
  have h₂ : index n ∈ groups X := by
    rw [groups,mem_range,index]
    split <;> omega
  simp [h₂]
theorem cauchy (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ s.card * ∑ i ∈ s, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖f i‖)

end Spec

end Estimate
end MX19
