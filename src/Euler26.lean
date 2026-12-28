import Shell26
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

theorem conductor {n m c : ℕ} (hn : Squarefree n) (d : m ∣ n)
    (hc : c^2 ∣ m) : c = 1 := by
  rw [sq] at hc
  exact Nat.isUnit_iff.mp (hn c (hc.trans d))

theorem primes_tau {n : ℕ} (hn : 0 < n) :
    (∏ _p ∈ n.primeFactors, (2:ℝ)) ≤ (n.divisors.card:ℝ) := by
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  apply prod_le_prod (fun _ _ => by norm_num)
  intro p hp
  have hh : 0 < n.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by simpa using hp : p ∈ n.factorization.support))
  change (2:ℝ) ≤ ↑(n.factorization p+1)
  exact_mod_cast (show 2 ≤ n.factorization p+1 by omega)

def euler (N : ℕ) (z : ℕ → ℂ) :=
  ∏ p ∈ N.primeFactors, (1 - z p / (p:ℂ))⁻¹

theorem euler_bound {N : ℕ} (hn : 0 < N) {z : ℕ → ℂ}
    (h : ∀ p ∈ N.primeFactors, ‖z p‖ ≤ 1) :
    ‖euler N z‖ ≤ (N.divisors.card:ℝ) := by
  rw [euler,norm_prod]
  apply le_trans _ (primes_tau hn)
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have ha : ‖z p/(p:ℂ)‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith [h p hp]
  have hb := norm_sub_norm_le (1:ℂ) (z p/p)
  rw [norm_one] at hb
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith)]
  linarith

end Spec

end Estimate
end MX19
