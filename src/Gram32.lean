import Bits32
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
variable {R M L : ℕ} {E : ℕ → ℝ}

theorem matrix32 (sf : Squarefree R) (h : Good31 R E) (hm : M ∣ R) (hl : L ∣ R) :
    ∑ d ∈ R.divisors, ∑ e ∈ R.divisors,
      row32 (corr31 E) R M d * row32 (corr31 E) R L e * gram32 (corr31 E) R d e =
      if M=L then 1 else 0 := by
  let g (p : ℕ) (a b : Bool) := localRow31 (corr31 E p) (bit32 M p) a *
    localRow31 (corr31 E p) (bit32 L p) b * (if a=b then 1 else corr31 E p)
  have aux (d : ℕ) :
      ∑ e ∈ R.divisors, row32 (corr31 E) R M d * row32 (corr31 E) R L e *
        gram32 (corr31 E) R d e = ∏ p ∈ R.primeFactors, ∑ b, g p (bit32 d p) b := by
    rw [← split32 sf (fun p b => g p (bit32 d p) b)]
    simp only [g,prod_mul_distrib,row32,gram32]
  simp_rw [aux]
  rw [split32 sf (fun p a => ∑ b, g p a b)]
  change (∏ p ∈ R.primeFactors, localGram31 (corr31 E p) (bit32 M p) (bit32 L p)) = _
  rw [tensor_ortho31 h, if_congr (bits_eq32 sf hm hl) rfl rfl]

theorem restrict_row32 (sf : Squarefree R) (hm : M ∣ R) (b : ℕ → ℝ)
    {d : ℕ} (hd : d ∈ R.divisors) :
    row32 b R M d = if d ∈ M.divisors then
        ∏ p ∈ M.primeFactors, localRow31 (b p) true (bit32 d p) else 0 := by
  have nz := ne_zero_of_dvd_ne_zero sf.ne_zero hm
  have sub := Nat.primeFactors_mono hm sf.ne_zero
  unfold row32
  split
  next h =>
    rw [← Finset.prod_subset sub]
    · exact prod_congr rfl fun p hp => by
        simp [bit32,Nat.dvd_of_mem_primeFactors hp]
    · intro p hp hk
      have hn : ¬p ∣ M := fun he => hk (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,he,nz⟩)
      have hh : ¬p ∣ d := fun he => hn (he.trans (Nat.dvd_of_mem_divisors h))
      simp [bit32,localRow31,hn,hh]
  next h =>
    have hv := Nat.dvd_of_mem_divisors hd
    have hs : ¬d.primeFactors ⊆ M.primeFactors := by
      intro hs
      have dv := (Nat.prod_primeFactors_dvd_iff nz).mpr hs
      rw [Nat.prod_primeFactors_of_squarefree (sf.squarefree_of_dvd hv)] at dv
      exact h (Nat.mem_divisors.mpr ⟨dv,nz⟩)
    obtain ⟨p,hp,hk⟩ := Finset.not_subset.mp hs
    have hn : ¬p ∣ M := fun he => hk (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,he,nz⟩)
    exact prod_eq_zero (Nat.primeFactors_mono hv sf.ne_zero hp)
      (by simp [bit32,localRow31,hn,Nat.dvd_of_mem_primeFactors hp])
end Spec

end Estimate
end MX19
