import Divisor36
import Polynomial36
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

structure Local36 (q : ℕ) (h : Bool) (b : ℕ → ℝ) where
  x : ℕ → ℂ
  y : ℕ → ℂ
  sum : ∀ p : ℕ, p.Prime → x p + y p = b p
  mul : ∀ p : ℕ, p.Prime → x p * y p = if p ∣ q then 0 else 1
  bound : ∀ p : ℕ, p.Prime → ‖x p‖ ≤ (p:ℝ)^theta31 h ∧ ‖y p‖ ≤ (p:ℝ)^theta31 h

namespace Local36
open tensor36
variable {b : ℕ → ℝ} (A : Local36 q h b)
def C (p r : ℕ) := coeff31 (A.x p) (A.y p) r
def value (m : ℕ) : ℝ := (∏ p ∈ m.primeFactors, A.C p (m.factorization p)).re

theorem cast (m : ℕ) :
    (A.value m:ℂ) = ∏ p ∈ m.primeFactors, A.C p (m.factorization p) := by
  have r (p : ℕ) (hp : p ∈ m.primeFactors) :
      A.C p (m.factorization p) = ((A.C p (m.factorization p)).re:ℂ) := by
    have v := Nat.prime_of_mem_primeFactors hp
    obtain ⟨z,hz⟩ := polynomial36.real (A.x p) (A.y p) (b p)
      (if p ∣ q then 0 else 1) (A.sum p v) (by rw [A.mul p v];split <;> simp)
      (m.factorization p)
    rw [C,hz,Complex.ofReal_re]
  have e := prod_congr (s₁:=m.primeFactors) rfl r
  unfold value
  rw [e,← Complex.ofReal_prod,Complex.ofReal_re]

theorem prime (hp : p.Prime) : A.value p = b p := by
  apply Complex.ofReal_injective
  rw [A.cast,hp.primeFactors,Finset.prod_singleton,hp.factorization_self,C,
    polynomial36.left,← A.sum p hp]
  simp [coeff31]

theorem widen (hm : m ≠ 0) (d : k ∣ m) :
    (A.value k:ℂ) = ∏ i : Axis m, A.C i.val (k.factorization i.val) := by
  rw [A.cast]
  change _ = ∏ i ∈ m.primeFactors.attach, A.C i.val (k.factorization i.val)
  rw [Finset.prod_attach m.primeFactors (fun p => A.C p (k.factorization p))]
  apply prod_subset (Nat.primeFactors_mono d hm)
  intro p _ hp
  have z : k.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [C,z,coeff31]

theorem pair (hd : m ≠ 0) (he : n ≠ 0) (p : ℕ) (hp : p.Prime) :
    A.C p (m.factorization p) * A.C p (n.factorization p) =
    ∑ r ∈ allowed q (m.gcd n) p, A.C p (m.factorization p-r+(n.factorization p-r)) := by
  rw [C,C,polynomial36.product,A.mul p hp,allowed,Nat.factorization_gcd hd he]
  change _ = ∑ r ∈ range ((if p ∣ q then 0 else min (m.factorization p) (n.factorization p))+1), _
  by_cases dv : p ∣ q
  · rw [if_pos dv,if_pos dv,sum_range_one,sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [C]
    intro r _ ne
    rw [zero_pow ne,zero_mul]
  simp [dv,C]
end Local36

end Spec

end Estimate
end MX19
