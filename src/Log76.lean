import Break76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX75 (stock)
def cubeless (q : ℕ) := ∀ p : ℕ, p.Prime → ¬p^3 ∣ q
def portion (q : ℕ) (P : Finset ℕ) := ∑ p ∈ P, if p ∣ q then log p else 0

theorem prime_log (hp : p.Prime) : 0 ≤ log p := log_nonneg
  (by exact_mod_cast hp.one_lt.le)

theorem log_short (hq : 0 < q) (hc : cubeless q) :
    log q ≤ 2*∑ p ∈ q.primeFactors, log p := by
  have he : ∏ i ∈ q.primeFactors, (i:ℝ)^q.factorization i = q := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  have hn (p : ℕ) (h : p ∈ q.primeFactors) : (p:ℝ)^q.factorization p ≠ 0 := by
    have hp := (Nat.prime_of_mem_primeFactors h).pos
    positivity
  have hx := Real.log_prod hn
  rw [he] at hx
  rw [hx,mul_sum]
  apply sum_le_sum
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  have hf : q.factorization p ≤ 2 := by
    by_contra! hh
    exact hc p hp ((hp.pow_dvd_iff_le_factorization hq.ne').mpr hh)
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (prime_log hp)

theorem mult_count (hu : Q ⊆ Icc 1 u) (d : ℕ) :
    (Q.filter fun q => d ∣ q).card ≤ u/d := by
  let A := Q.filter fun q => d ∣ q
  have hs : A.image (fun q => q/d) ⊆ Icc 1 (u/d) := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    obtain ⟨hh,hd⟩ := mem_filter.mp hq
    obtain ⟨hp,hv⟩ := mem_Icc.mp (hu hh)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp),
      Nat.div_le_div_right hv⟩
  have he (q : ℕ) (hq : q ∈ A) := Nat.mul_div_cancel' (mem_filter.mp hq).2
  have hv := card_le_card hs
  rw [card_image_of_injOn (show Set.InjOn (fun q => q/d) ↑A from fun i hi j hj h =>
    (he i hi).symm.trans ((congrArg (d*·) h).trans (he j hj))),Nat.card_Icc] at hv
  simpa using hv

theorem mult_real (hu : Q ⊆ Icc 1 u) (hd : 0 < d) :
    ((Q.filter fun q => d ∣ q).card:ℝ) ≤ (u:ℝ)/d := by
  apply (Nat.cast_le.mpr (mult_count hu d)).trans
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self u d

theorem portion_bound (hu : Q ⊆ Icc 1 u) (hy : 0 < Y) :
    (∑ q ∈ Q, portion q (stock Y)) ≤ (u:ℝ)*(2*log Y) := by
  have hp (p : ℕ) (h : p ∈ stock Y) : p.Prime ∧ p ≤ Y :=
    ⟨(Nat.mem_primesBelow.mp h).2,Nat.le_of_lt_succ (Nat.mem_primesBelow.mp h).1⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (MX75.log_weight hy hp) (Nat.cast_nonneg _))
  rw [mul_sum]
  unfold portion
  rw [sum_comm]
  apply sum_le_sum
  intro p h
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (mult_real hu (hp p h).1.pos)
    (prime_log (hp p h).1)).trans_eq (by ring)

end MX76
