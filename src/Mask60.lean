import Full59
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

def primes (R B : ℕ) := R.primeFactors.filter (fun p => ¬ p ∣ B)
def hit (R B k : ℕ) := (primes R B).filter (· ∣ k)
def factor (s : Finset ℕ) := ∏ p ∈ s, p

variable {R B k P : ℕ} {s : Finset ℕ}

theorem masked (hr : 0 < R) (hk : k.Coprime B) :
    (hit R B k).Nonempty ↔ ¬k.Coprime R := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  simp only [hit,primes,Finset.Nonempty,mem_filter,Nat.mem_primeFactors]
  constructor
  · rintro ⟨p,⟨⟨hp,hd,-⟩,-⟩,he⟩
    exact ⟨p,hp,he,hd⟩
  · rintro ⟨p,hp,he,hd⟩
    exact ⟨p,⟨⟨hp,hd,hr.ne'⟩,hp.coprime_iff_not_dvd.mp (hk.of_dvd_left he)⟩,he⟩

theorem prime_of_mask (hs : s ⊆ primes R B) {p : ℕ} (h : p ∈ s) :
    p.Prime ∧ p ∣ R ∧ ¬p ∣ B := by
  obtain ⟨h,hb⟩ := mem_filter.mp (hs h)
  exact ⟨(Nat.mem_primeFactors.mp h).1,(Nat.mem_primeFactors.mp h).2.1,hb⟩

theorem factor_iff (hs : s ⊆ primes R B) :
    factor s ∣ k ↔ s ⊆ hit R B k := by
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨hs hp,(dvd_prod_of_mem (fun p => p) hp).trans h⟩
  · intro h
    exact prod_primes_dvd k (fun _ hp => (prime_of_mask hs hp).1.prime)
      fun p hp => (mem_filter.mp (h hp)).2

theorem sq_mask (hs : s ⊆ primes R B) : Squarefree (factor s) := by
  induction s using Finset.induction_on with
  | empty => simp [factor]
  | @insert p s h ih =>
    have hp := (prime_of_mask hs (mem_insert_self p s)).1
    have he : s ⊆ primes R B := (subset_insert p s).trans hs
    rw [factor,prod_insert h,Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right ?_,hp.squarefree,ih he⟩
    intro q hq
    exact (Nat.coprime_primes hp (prime_of_mask he hq).1).mpr (by rintro rfl; contradiction)

theorem make_level {A : ℕ} (hs : s ⊆ primes R B) (hr : 0 < R)
    (hb : 0 < B) (hp : 0 < P) (ha : 0 < A) (hf : Squarefree P)
    (hx : R.Coprime P) (hc : B.Coprime P) (hh : A.Coprime P) :
    Level (B*(factor s*P)) B (factor s*P) P A := by
  have hd : factor s ∣ R := prod_primes_dvd R
    (fun p h => (prime_of_mask hs h).1.prime) (fun p h => (prime_of_mask hs h).2.1)
  have hq := Nat.pos_of_dvd_of_pos hd hr
  have h₁ : B.Coprime (factor s) := Nat.Coprime.prod_right fun p h =>
    ((prime_of_mask hs h).1.coprime_iff_not_dvd.mpr (prime_of_mask hs h).2.2).symm
  exact ⟨rfl,Nat.coprime_mul_iff_right.mpr ⟨h₁,hc⟩,
    Nat.squarefree_mul_iff.mpr ⟨hx.of_dvd_left hd,sq_mask hs,hf⟩,dvd_mul_left _ _,hh,
    by positivity,ha⟩

end MX60
