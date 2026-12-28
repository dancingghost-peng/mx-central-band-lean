import Realize31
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
open Set

open scoped Topology
def bit32 (d p : ℕ) : Bool := decide (p ∣ d)

theorem split32 {R : ℕ} (sf : Squarefree R) (g : ℕ → Bool → ℝ) :
    (∑ d ∈ R.divisors, ∏ p ∈ R.primeFactors, g p (bit32 d p)) =
    ∏ p ∈ R.primeFactors, ∑ v : Bool, g p v := by
  simp_rw [Fintype.sum_bool]
  rw [Finset.prod_add]
  have hd {d : ℕ} (h : d ∈ R.divisors) := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors h) sf.ne_zero
  have he {d : ℕ} (h : d ∈ R.divisors) := Nat.prod_primeFactors_of_squarefree
    (sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors h))
  refine Finset.sum_bij (fun d _ => d.primeFactors) (fun d h => mem_powerset.mpr (hd h)) ?_ ?_ ?_
  · intro d h e k eq
    exact (he h).symm.trans (eq ▸ he k)
  · intro s hs
    have sub := mem_powerset.mp hs
    refine ⟨∏ p ∈ s, p, Nat.mem_divisors.mpr ⟨?_,sf.ne_zero⟩,
      Nat.primeFactors_prod (fun p h => Nat.prime_of_mem_primeFactors (sub h))⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_of_squarefree sf).dvd
  · intro d h
    have e (p : ℕ) (hp : p ∈ R.primeFactors) :
        bit32 d p = true ↔ p ∈ d.primeFactors := by
      simp [bit32,Nat.mem_primeFactors,Nat.prime_of_mem_primeFactors hp,(Nat.pos_of_mem_divisors h).ne']
    rw [← Finset.prod_sdiff (hd h),mul_comm]
    congr 1
    · exact prod_congr rfl (fun p hp => by rw [(e _ (hd h hp)).mpr hp])
    · apply prod_congr rfl
      intro p hp
      have hh := Finset.mem_sdiff.mp hp
      rw [Bool.eq_false_iff.mpr (mt (e p hh.1).mp hh.2)]

theorem bits_eq32 {R M L : ℕ} (sf : Squarefree R) (hm : M ∣ R) (hl : L ∣ R) :
    (∀ p ∈ R.primeFactors, bit32 M p = bit32 L p) ↔ M = L := by
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  have e : M.primeFactors = L.primeFactors := by
    ext p
    by_cases hp : p ∈ R.primeFactors
    · have s := h p hp
      simp only [bit32,decide_eq_decide] at s
      simp [Nat.mem_primeFactors,s,ne_zero_of_dvd_ne_zero sf.ne_zero hm,
        ne_zero_of_dvd_ne_zero sf.ne_zero hl]
    · exact iff_of_false (mt (fun h => Nat.primeFactors_mono hm sf.ne_zero h) hp)
        (mt (fun h => Nat.primeFactors_mono hl sf.ne_zero h) hp)
  exact (Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd hm)).symm.trans
    ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) e).trans
      (Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd hl)))

def row32 (b : ℕ → ℝ) (R M d : ℕ) :=
  ∏ p ∈ R.primeFactors, localRow31 (b p) (bit32 M p) (bit32 d p)
def gram32 (b : ℕ → ℝ) (R d e : ℕ) :=
  ∏ p ∈ R.primeFactors, if bit32 d p = bit32 e p then 1 else b p
end Spec

end Estimate
end MX19
