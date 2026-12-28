import Removed48
import Growth25
import Mathlib.NumberTheory.Harmonic.Bounds
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter ArithmeticFunction
variable {H X t : ℕ} {Q : Finset ℕ} {U : ℝ}
theorem phi (hq : Q ⊆ Icc 1 H)
    (hτ : ∀ n ≤ H^2, (n.divisors.card:ℝ) ≤ U) (hu : 1 ≤ U) (hl : Real.log H ≤ U) :
    ∑ q ∈ Q, 1/(q.totient:ℝ) ≤ 2*U^2 := by
  have ha := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  apply (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity)).trans
  apply le_trans (b:=∑ q ∈ Icc 1 H, U*(q:ℝ)⁻¹)
  · apply sum_le_sum
    intro q hh
    obtain ⟨hp,hq'⟩ := mem_Icc.mp hh
    have hf := Nat.totient_pos.mpr hp
    have he : q ≤ q.divisors.card*q.totient := by
      calc
        _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
        _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
          Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        _ = _ := by rw [sum_const,smul_eq_mul]
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (show (q:ℝ) ≤ q.divisors.card*(q.totient:ℝ) by exact_mod_cast he).trans
      (mul_le_mul_of_nonneg_right (hτ q (hq'.trans (by nlinarith))) (by positivity))
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ U)).trans
  nlinarith
theorem unit_bound (s : Support H) (X t : ℕ) (hq : Q ⊆ Icc 1 H)
    (hτ : ∀ n ≤ H^2, (n.divisors.card:ℝ) ≤ U) (hu : 1 ≤ U) (hl : Real.log H ≤ U) :
    cost s X t Q 0 ≤ U*(2*U^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (phi hq hτ hu hl) (by linarith : 0 ≤ U))
  rw [cost,mul_sum]
  apply sum_le_sum
  intro q hh
  obtain ⟨hp,hq'⟩ := mem_Icc.mp (hq hh)
  apply (abs_sum_le_sum_abs _ _).trans
  let T := (range t).filter fun j => (j+1).Prime ∧ ¬(j+1).Coprime q
  have ht : T.card ≤ q.divisors.card := by
    apply card_le_card_of_injOn (fun j => j+1)
    · intro j hj
      obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
      exact Nat.mem_divisors.mpr ⟨Classical.byContradiction fun hd => hb (ha.coprime_iff_not_dvd.mpr hd),by omega⟩
    · intro a _ b _ he; exact Nat.add_right_cancel he
  have he : (∑ j ∈ range t, |atN s X q (j+1) 0|) = T.card*(1/(q.totient:ℝ)) := by
    have h (j : ℕ) : |atN s X q (j+1) 0| =
        if (j+1).Prime ∧ ¬(j+1).Coprime q then 1/(q.totient:ℝ) else 0 := by
      simp only [atN,line,unitLoss,if_true,mul_one]; split <;> simp
    simp_rw [h]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr ht).trans (hτ _ (hq'.trans (by nlinarith)))) (by positivity)
theorem thin_cost (s : Support H) (i : ℕ) (hx : X ≤ H^2) (ht : t < X)
    (hq : Q ⊆ Icc 1 H) (hτ : ∀ n ≤ H^2, (n.divisors.card:ℝ) ≤ U)
    (hu : 1 ≤ U) (hl : Real.log H ≤ U) (T : Finset ℕ)
    (hh : ∀ n : ℕ, 0 < n → n ≤ t → ∀ q, |atN s X q n i| ≤
      if n ∈ T then |residue X q n| else 0) :
    cost s X t Q i ≤ (T.card:ℝ)*(3*U^2) := by
  unfold cost early
  apply (sum_le_sum fun q _ => abs_sum_le_sum_abs (fun j => atN s X q (j+1) i) (range t)).trans
  rw [sum_comm]
  let S := (range t).filter (fun j => j+1 ∈ T)
  have hc : S.card ≤ T.card :=
    card_le_card_of_injOn (fun j => j+1) (fun _ hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ he => Nat.add_right_cancel he)
  calc
    _ ≤ ∑ j ∈ range t, if j+1 ∈ T then 3*U^2 else 0 := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      apply (sum_le_sum fun q _ => hh (j+1) (by omega) hj' q).trans
      by_cases hm : j+1 ∈ T
      · simp only [if_pos hm]
        apply (residue_sum Q (lt_of_le_of_lt hj' ht)).trans
        exact (add_le_add (hτ _ ((Nat.sub_le _ _).trans hx)) (phi hq hτ hu hl)).trans (by nlinarith)
      simp [hm]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
end MX48
