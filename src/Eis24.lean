import Shape24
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

variable {M q n s P X : ℕ} {C : ℝ} {ρ : ℕ → ℂ}

structure Eisenstein (M q : ℕ) (C : ℝ) (ρ : ℕ → ℂ) where
  lead : ℕ → ℂ
  coeff : ℕ → ℕ → ℕ → ℂ
  first : ∀ n, 0 < n → ‖lead n‖ ≤ C
  unit : ∀ n δ c, ‖coeff n δ c‖ ≤ 1
  expansion : ∀ n, 0 < n → ρ n =
    lead n / ((Real.sqrt q * Real.sqrt M : ℝ):ℂ) *
      ∑ δ ∈ M.divisors, if δ ∣ n then
        (δ:ℂ) * ∑ c ∈ (n/δ).divisors, coeff n δ c else 0

theorem eis_point (u : Eisenstein M q C ρ) (hn : 0 < n)
    (hM : 0 < M) (hq : 0 < q) (hd : M ∣ q) :
    ‖ρ n‖ ≤ C*M.divisors.card*n.divisors.card *
      (Real.sqrt (n.gcd q:ℝ) / Real.sqrt q) := by
  have hc := (norm_nonneg _).trans (u.first n hn)
  let A := Real.sqrt M * Real.sqrt (n.gcd q:ℝ) * n.divisors.card
  have ha : 0 ≤ A := by unfold A; positivity
  have hh (δ : ℕ) (hδ : δ ∈ M.divisors) :
      ‖if δ ∣ n then (δ:ℂ) * ∑ c ∈ (n/δ).divisors, u.coeff n δ c else 0‖ ≤ A := by
    split
    · rename_i h
      have hm := (Nat.mem_divisors.mp hδ).1
      have h₁ : (δ:ℝ) ≤ Real.sqrt M * Real.sqrt (n.gcd q:ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.le_sqrt_of_sq_le
        rw [sq]
        exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hM hm)
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hn) (Nat.dvd_gcd h (hm.trans hd)))
      rw [norm_mul,Complex.norm_natCast]
      apply mul_le_mul h₁ _ (norm_nonneg _) (by positivity)
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun c _ => u.unit n δ c)).trans
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast divisors_le (Nat.div_dvd_of_dvd h) hn
    · simpa using ha
  rw [u.expansion n hn,norm_mul,norm_div,Complex.norm_of_nonneg (by positivity)]
  apply (mul_le_mul (div_le_div_of_nonneg_right (u.first n hn) (by positivity))
    ((norm_sum_le _ _).trans (sum_le_sum hh)) (norm_nonneg _) (by positivity)).trans
  rw [sum_const,nsmul_eq_mul]
  unfold A
  exact le_of_eq (by field_simp)

theorem eis_left (h : P.Coprime n) (hp : 0 < P) (hs : 0 < s) :
    Real.sqrt (n.gcd (s*P):ℝ)/Real.sqrt (s*P:ℕ) ≤ 1/Real.sqrt P := by
  have he := (h.symm.of_dvd_left (Nat.gcd_dvd_left n (s*P))).dvd_of_dvd_mul_right
    (Nat.gcd_dvd_right n (s*P))
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  gcongr
  exact Nat.le_of_dvd hs he

theorem eis_right (S : Finset ℕ) (hq : 0 < q) (N : ℕ) (hs : ∀ l ∈ S, 0 < l ∧ l ≤ N) :
    ∑ l ∈ S, Real.sqrt (l.gcd q:ℝ) ≤ (N:ℝ)*q.divisors.card := by
  have hh := levels (P:=1) (by decide) hq (Nat.coprime_one_left q)
    (fun l h => ⟨(hs l h).1,(hs l h).2,one_dvd _⟩ : ∀ l ∈ S, 1 ≤ l ∧ l ≤ N ∧ 1 ∣ l)
  rw [mul_one] at hh
  apply (sum_le_sum (fun l _ => sqrt_gcd l hq)).trans
  exact_mod_cast hh

end Estimate
end MX19
