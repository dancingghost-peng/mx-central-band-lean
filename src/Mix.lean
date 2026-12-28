import Spectral
noncomputable section
open Finset
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The exponent on the oldform factor is 7/64. After squaring
one needs (M/b)^(7/32) ≤ M/b. -/
theorem old_index {M b : ℝ} (hb : 0 < b) (hm : b ≤ M) :
    b^2 / M * (M/b)^((7:ℝ)/32) ≤ b := by
  have hM := hb.trans_le hm
  have hr := Real.rpow_le_rpow_of_exponent_le ((one_le_div hb).mpr hm)
    (by norm_num : (7:ℝ)/32 ≤ 1)
  rw [Real.rpow_one] at hr
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ b^2/M)).trans
  exact le_of_eq (by field_simp)

/-- Splitting by e | (D,l₀). x = F/a₀ and y = x*(x+rB/(b₁v))/P, with
a fixed numerical constant allowed in the second term. The scalar here
is the spectral norm after summing the pieces by Minkowski. -/
theorem sum_hecke_norms (E : Finset ℕ) (A W : ℕ → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : ∀ i ∈ E, 0 ≤ A i)
    (hw : ∀ i ∈ E, (W i)^2 ≤ A i*x/(i:ℝ) + A i^2*y/(i:ℝ)^2) :
    ∑ i ∈ E, W i ≤
      Real.sqrt ((∑ i ∈ E, A i) * (∑ i ∈ E, x/(i:ℝ))) +
      (∑ i ∈ E, A i/(i:ℝ)) * Real.sqrt y := by
  let d := fun i => Real.sqrt (A i) * Real.sqrt (x/(i:ℝ))
  let n := fun i => A i/(i:ℝ) * Real.sqrt y
  have hd i (hi : i ∈ E) : d i ^ 2 = A i*x/(i:ℝ) := by
    unfold d
    rw [mul_pow,Real.sq_sqrt (ha i hi),Real.sq_sqrt (by positivity)]
    ring
  have hn i : n i ^ 2 = A i^2*y/(i:ℝ)^2 := by
    unfold n
    rw [mul_pow, div_pow, Real.sq_sqrt hy]; ring
  have h i (hi : i ∈ E) : W i ≤ d i + n i := by
    have h0 : 0 ≤ d i := by unfold d; positivity
    have h1 : 0 ≤ n i := by have := ha i hi; unfold n; positivity
    have hh := hw i hi
    rw [← hd i hi, ← hn] at hh
    nlinarith [mul_nonneg h0 h1]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib]
  apply add_le_add
  · apply Real.le_sqrt_of_sq_le
    apply (sum_mul_sq_le_sq_mul_sq E (fun i => Real.sqrt (A i))
      (fun i => Real.sqrt (x/(i:ℝ)))).trans
    exact le_of_eq (congrArg₂ (· * ·) (sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi))
      (sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)))
  · unfold n
    rw [sum_mul]

/-- The weighted count of the e fibres comes from the SAME d support. -/
theorem e_count (D E : Finset ℕ) (h : ℕ → ℕ) (cap : ℕ)
    (hc : ∀ d ∈ D, ((h d).divisors).card ≤ cap)
    (hp : ∀ d ∈ D, h d ≠ 0) :
    ∑ e ∈ E, (D.filter fun d => e ∣ h d).card ≤ D.card*cap := by
  rw [← smul_eq_mul,← sum_const]
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, ← card_eq_sum_ones]
  apply le_trans _ (hc d hd)
  apply card_le_card
  intro e he
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,hp d hd⟩
end MX18
