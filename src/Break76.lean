import Smooth76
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

def clean (Y Z m : ℕ) := ∀ p : ℕ, p.Prime → Y < p → p ≤ Z → ¬p ∣ m
def coarse (Z m : ℕ) := ∀ p ∈ m.primeFactors, Z < p
def big (Z m : ℕ) := m.divisors.filter (coarse Z)

theorem prime_in {S : Finset ℕ} (hs : S ⊆ q.primeFactors) (hp : p.Prime)
    (hd : p ∣ ∏ i ∈ S, i^(q.factorization i)) : p ∈ S := by
  obtain ⟨i,hi,hv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he : p = i := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (hs hi))).mp (hp.dvd_of_dvd_pow hv)
  exact he.symm ▸ hi

theorem split (hq : 0 < q) (ha : clean Y Z q) :
    ∃ a b : ℕ, a ∈ (Y+1).smoothNumbers ∧ coarse Z b ∧ a*b=q := by
  let S := q.primeFactors.filter (fun p => p ≤ Y)
  let T := q.primeFactors.filter (fun p => ¬ p ≤ Y)
  let f := fun p => p^(q.factorization p)
  refine ⟨∏ p ∈ S, f p,∏ p ∈ T, f p,?_,?_,?_⟩
  · apply Nat.mem_smoothNumbers'.mpr
    intro p hp hd
    exact Nat.lt_succ_of_le (mem_filter.mp (show p ∈ S from prime_in (filter_subset _ _) hp hd)).2
  · intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨hm,hb⟩ := mem_filter.mp (show p ∈ T from prime_in (filter_subset _ _) hp hd)
    exact lt_of_not_ge (fun hle => ha p hp (lt_of_not_ge hb) hle (Nat.dvd_of_mem_primeFactors hm))
  exact (prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ Y) f).trans
    (Nat.prod_primeFactors_pow_factorization hq.ne').symm

theorem restrict_split (hm : 0 < m) (hv : q ∣ m) (ha : clean Y Z q) :
    q ∈ ((pieces Y m) ×ˢ (big Z m)).image (fun x => x.1*x.2) := by
  obtain ⟨a,b,hs,hb,rfl⟩ := split (Nat.pos_of_dvd_of_pos hv hm) ha
  exact mem_image.mpr ⟨(a,b),mem_product.mpr
    ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans hv,hm.ne'⟩,hs⟩,
     mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans hv,hm.ne'⟩,hb⟩⟩,rfl⟩

end MX76
