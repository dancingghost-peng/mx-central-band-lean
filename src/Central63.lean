import Frame63
open Finset
noncomputable section
namespace MX63
open Filter MX61 MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

namespace Central
variable {q v e X n : ℕ} {P : Finset ℕ}

theorem switch (h : X-n = q*v) (hv : 0 < v) :
    e ∣ q ↔ v*e ∣ X-n := by
  rw [h,mul_comm q,mul_dvd_mul_iff_left hv.ne']

def localDen (v p : ℕ) := if p ∣ v then p else p-1

theorem price (v : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Nat.totient (v * ∏ p ∈ P, p) =
    Nat.totient v * ∏ p ∈ P, localDen v p := by
  induction P using Finset.induction_on generalizing v with
  | empty => simp
  | @insert p S h ih =>
    have a := hp p (mem_insert_self ..)
    have b : ∀ t ∈ S, Nat.Prime t := fun t ht => hp _ (mem_insert_of_mem ht)
    have ht : Nat.totient (p*v) = Nat.totient v * localDen v p := by
      unfold localDen
      split
      · rw [Nat.totient_mul_of_prime_of_dvd a (by assumption),mul_comm]
      · rw [Nat.totient_mul_of_prime_of_not_dvd a (by assumption),mul_comm]
    have he : ∏ t ∈ S, localDen (p*v) t = ∏ t ∈ S, localDen v t := by
      refine prod_congr rfl ?_
      intro t h'
      have nd : ¬ t ∣ p := fun g => h (((Nat.prime_dvd_prime_iff_eq (b t h') a).mp g) ▸ h')
      simp [localDen,(b t h').dvd_mul,nd]
    rw [prod_insert h,prod_insert h,←mul_assoc,mul_comm v p,ih _ b,ht,he,mul_assoc]

/-- Full local product. Truncation must be made by an upper Bonferroni sum. -/
theorem fullProduct (v : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (∑ S ∈ P.powerset, (-1:ℝ)^S.card / Nat.totient (v * ∏ p ∈ S, p)) =
      (Nat.totient v:ℝ)⁻¹ * ∏ p ∈ P, (1-(localDen v p:ℝ)⁻¹) := by
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add,mul_sum]
  refine sum_congr rfl ?_
  intro S hS
  have ht := price (P:=S) v (fun p h => hp p ((mem_powerset.mp hS) h))
  rw [ht,Nat.cast_mul,Nat.cast_prod,prod_neg,prod_inv_distrib,div_eq_mul_inv,mul_inv]
  ring

theorem widened :
    let γ := (1:ℝ)/1000000
    3-2*γ > 9/4 ∧ 24/10-2*γ > 9/4 ∧
      (245/100-γ)*15/16-65535*γ/16 > 229/100 ∧
      (245/100-γ)*15/16-65535*γ/16 > 9/4 := by norm_num

theorem offExponent {d r : ℝ} (hd : 46/100 ≤ d) (hr : r ≤ 13/1000)
    (_hr0 : 0 ≤ r) : 7*r-d/2 ≤ -1/10 ∧ 10*r-d/2 ≤ -1/10 := by
  constructor <;> linarith

end Central
end MX63
