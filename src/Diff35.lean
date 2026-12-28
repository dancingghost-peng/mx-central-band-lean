import Flip35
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

theorem oneSide35 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (m*r*p))
    (g : New33 U (m*p) h k G) (hd : d ∣ r)
    (hq : q ∣ m*r) (f : F ∈ U q h k) (he : e ∣ m*r*p/q) :
    pet32 (μ33 (m*r*p)) (dilate31 e F) (dilate31 d G) = 0 := by
  have hp := Fact.out (p:=p.Prime)
  have eq : m*r*p/q = m*r/q*p := by
    have pos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (left33 sf).ne_zero hq)
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_div_cancel' (hq.trans (dvd_mul_right _ _)),← mul_assoc,Nat.mul_div_cancel' hq]
  rw [eq] at he
  obtain ⟨b,i,hi,rfl⟩ := divstep33 hp he
  have u := old_at33 a (left33 sf) hq f hi
  rw [← dildil33]
  cases b
  · rw [show next33 false p = 1 by rfl,dilone33]
    exact newStay35 a sf g hd u
  exact newGo35 a sf g hd u

theorem missing35 (a : Forms33 U phase33) (sf : Squarefree n)
    (hq : q ∣ n) (hr : r ∣ n) (f : F ∈ U q h k) (g : New33 U r h k G)
    (hd : d ∣ n/q) (he : e ∣ n/r) (hp : p.Prime) (pr : p ∣ r) (pq : ¬ p ∣ q) :
    pet32 (μ33 n) (dilate31 d F) (dilate31 e G) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,em⟩ := pr
  rw [mul_comm] at em
  subst r
  obtain ⟨t,rfl⟩ := hr
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul sf.ne_zero))] at he
  rw [show m*p*t = m*t*p by ring] at hq hd sf ⊢
  have u := (hp.coprime_iff_not_dvd.mpr pq).symm.dvd_mul_right.mp hq
  exact oneSide35 a sf g he u f hd

theorem diff35 (a : Forms33 U phase33) (sf : Squarefree n)
    (hq : q ∣ n) (hr : r ∣ n) (f : New33 U q h k F) (g : New33 U r h k G)
    (hd : d ∣ n/q) (he : e ∣ n/r) (ne : q ≠ r) :
    pet32 (μ33 n) (dilate31 d F) (dilate31 e G) = 0 := by
  have uq := sf.squarefree_of_dvd hq
  have ur := sf.squarefree_of_dvd hr
  have neq : q.primeFactors ≠ r.primeFactors := by
    intro t
    exact ne ((Nat.prod_primeFactors_of_squarefree uq).symm.trans
      (by rw [t,Nat.prod_primeFactors_of_squarefree ur]))
  by_contra nz
  apply neq
  ext p
  constructor
  · intro hp
    have u := Nat.prime_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨u,?_,ur.ne_zero⟩
    by_contra v
    have z := missing35 a sf hr hq g.1 f he hd u (Nat.dvd_of_mem_primeFactors hp) v
    apply nz
    rw [← swap33,z,star_zero]
  intro hp
  have u := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨u,by
    by_contra v
    exact nz (missing35 a sf hq hr f.1 g hd he u (Nat.dvd_of_mem_primeFactors hp) v),uq.ne_zero⟩

end Spec

end Estimate
end MX19
