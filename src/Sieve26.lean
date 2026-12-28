import Split26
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

variable {q X : ℕ} {C A : ℝ} {f : Family q}
structure Dyadic (f : Family q) (C : ℝ) (X : ℕ) : Prop where
  nn : 0 ≤ C
  block : ∀ (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ), 1/2 ≤ N →
    (∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) → s.sup id ≤ X →
    ∑ i ∈ f.I, f.w i * ‖col s v (f.eig i)‖^2 ≤ lsPrice q C s v
theorem Dyadic.join (h : Dyadic f C X) (ha : 0 ≤ A)
    (e : ∀ i ∈ f.I, ∀ x ∈ X.divisors, |f.eig i x| ≤ A) :
    Sieve f X ((groups X).card*C) A := by
  refine ⟨ha,e,?_⟩
  intro s v ps hs
  let B := fun j i => col (seg s j) v (f.eig i)
  have bound (j : ℕ) :
      ∑ i ∈ f.I, f.w i * ‖B j i‖^2 ≤ C*(1+((s.sup id:ℕ):ℝ)/q) *
        ∑ n ∈ seg s j, ‖v n‖^2 := by
    have hj : (seg s j).sup id ≤ s.sup id := sup_mono (filter_subset _ _)
    have hh : 1/2 ≤ bottom j :=
      div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)
    apply (h.block (seg s j) v _ hh (fun _ hn => (seg_range ps hn).2) (hj.trans hs)).trans
    have := h.nn
    unfold lsPrice
    gcongr
  calc
    _ ≤ ∑ i ∈ f.I, f.w i * ((groups X).card * ∑ j ∈ groups X, ‖B j i‖^2) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (f.hw i hi)
      have u := cauchy (groups X) (fun j => B j i)
      simp only [B,col,partition hs (fun n => v n*(f.eig i n:ℂ))] at u
      exact u
    _ = (groups X).card * ∑ j ∈ groups X, ∑ i ∈ f.I, f.w i * ‖B j i‖^2 := by
      rw [sum_comm (s:=groups X),mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum,mul_left_comm]
    _ ≤ (groups X).card * ∑ j ∈ groups X,
        C*(1+((s.sup id:ℕ):ℝ)/q) * ∑ n ∈ seg s j, ‖v n‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bound i) (by positivity)
    _ = _ := by
      rw [← mul_sum,partition hs (fun n => ‖v n‖^2),lsPrice]
      ring

end Spec

end Estimate
end MX19
