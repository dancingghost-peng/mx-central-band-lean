import Signed36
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

namespace tensor36
abbrev Axis (m : ℕ) := ↥m.primeFactors
theorem prime (i : Axis m) : i.val.Prime := Nat.prime_of_mem_primeFactors i.property
def num (u : Axis m → ℕ) := ∏ i : Axis m, i.val ^ (u i)
theorem pos (u : Axis m → ℕ) : num u ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (prime i).ne_zero
theorem index (u : Axis m → ℕ) (p : ℕ) :
    (num u).factorization p = if e : p ∈ m.primeFactors then u ⟨p,e⟩ else 0 := by
  rw [num,Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (prime i).ne_zero)]
  have z (i : Axis m) (ne : i.val ≠ p) : (i.val ^ u i).factorization p = 0 := by
    rw [Nat.factorization_pow,(prime i).factorization]
    simp [ne]
  split
  next e =>
    rw [sum_eq_single_of_mem (⟨p,e⟩ : Axis m) (mem_univ _) (fun i _ h => z i
      (fun a => h (Subtype.ext a)))]
    exact Nat.factorization_pow_self (prime (⟨p,e⟩ : Axis m))
  next e => exact sum_eq_zero fun i _ => z i (fun h => e (h ▸ i.property))

def vals (m c : ℕ) (i : Axis m) := c.factorization i.val

theorem back (h : k ∣ m) (hm : m ≠ 0) : num (vals m k) = k := by
  have hk := ne_zero_of_dvd_ne_zero hm h
  apply Nat.dvd_antisymm
  · apply (Nat.factorization_le_iff_dvd (pos _) hk).mp
    intro p
    rw [index]
    split
    · exact le_rfl
    exact Nat.zero_le _
  apply (Nat.factorization_le_iff_dvd hk (pos _)).mp
  intro p
  rw [index]
  split
  · exact le_rfl
  next e =>
    have v : k.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun a => e (Nat.primeFactors_mono h hm (by simpa using a)))
    exact v.le

def allowed (q d p : ℕ) := range ((if p ∣ q then 0 else d.factorization p)+1)

theorem tensor (q : ℕ) (hm : m ≠ 0) (h : k ∣ m) (B : Axis m → ℕ → ℂ) :
    (∏ i : Axis m, ∑ r ∈ allowed q k i.val, B i r) =
    ∑ c ∈ k.divisors.filter (fun d => d.Coprime q), ∏ i : Axis m, B i (vals m c i) := by
  rw [prod_univ_sum]
  symm
  have hk := ne_zero_of_dvd_ne_zero hm h
  apply sum_bij (fun c _ => vals m c)
  · intro c hc
    obtain ⟨hc,cp⟩ := mem_filter.mp hc
    have d := (Nat.mem_divisors.mp hc).1
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [allowed,Finset.mem_range,Nat.lt_succ_iff,vals]
    split
    next v =>
      exact (Nat.factorization_eq_zero_of_not_dvd
        ((prime i).coprime_iff_not_dvd.mp (cp.symm.of_dvd_left v))).le
    exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hk d) hk).mpr d _
  · intro c hc d hd eq
    have u := back ((Nat.mem_divisors.mp (mem_filter.mp hc).1).1.trans h) hm
    have v := back ((Nat.mem_divisors.mp (mem_filter.mp hd).1).1.trans h) hm
    exact u.symm.trans ((congrArg num eq).trans v)
  · intro u hu
    have t (p : ℕ) : (num u).factorization p ≤ if p ∣ q then 0 else k.factorization p := by
      rw [index]
      split
      next e =>
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu (⟨p,e⟩ : Axis m)))
      exact Nat.zero_le _
    have d : num u ∣ k := by
      apply (Nat.factorization_le_iff_dvd (pos u) hk).mp
      intro p
      exact (t p).trans (by split;exact Nat.zero_le _;exact le_rfl)
    have cp : (num u).Coprime q := by
      apply Nat.coprime_of_dvd
      intro p hp v w
      have z := t p
      rw [if_pos w,Nat.le_zero] at z
      exact (Nat.factorization_eq_zero_iff _ _).mp z |>.elim (fun g => g hp)
        (fun b => b.elim (fun g => g v) (fun g => pos u g))
    refine ⟨num u,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d,hk⟩,cp⟩,?_⟩
    funext i
    rw [vals,index,dif_pos i.property]
  intro c _
  rfl
end tensor36

end Spec

end Estimate
end MX19
