import Direct35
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

theorem scalarPrime35 {L : ℕ → ℝ} (law : hecke31 n L) (hp : p.Prime) (hm : 0 < m) :
    L p * L m = L (p*m) + if n.Coprime p ∧ p ∣ m then L (m/p) else 0 := by
  rw [law p m hp.pos hm]
  by_cases v : p ∣ m
  · rw [Nat.gcd_eq_left v,hp.divisors,Finset.sum_filter,
      Finset.sum_insert (by simp [hp.ne_one.symm]),Finset.sum_singleton]
    simp [Nat.div_self hp.pos,v,show p.Coprime n = n.Coprime p from propext Nat.coprime_comm]
  rw [(hp.coprime_iff_not_dvd.mpr v).gcd_eq_one]
  simp [v,Finset.sum_filter]

def Rec35 (n : ℕ) (L : ℕ → ℝ) (c : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
    (L p:ℂ) * c m = c (p*m) + if n.Coprime p ∧ p ∣ m then c (m/p) else 0

theorem fromPrime35 {L : ℕ → ℝ} (law : hecke31 n L) (one : L 1 = 1)
    {c : ℕ → ℂ} (u : Rec35 n L c) : ∀ m, 0 < m → c m = c 1 * (L m:ℂ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    by_cases b : r = 1
    · simp [b,one]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd b
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hr.ne')
    have lt : m < p*m := by nlinarith [hp.one_lt]
    have a := u p hp m hm
    rw [ih m lt hm] at a
    have e := congrArg (fun x : ℝ => (x:ℂ)) (scalarPrime35 law hp hm)
    by_cases v : n.Coprime p ∧ p ∣ m
    · rw [if_pos v,ih (m/p) (lt_of_le_of_lt (Nat.div_le_self _ _) lt)
        (Nat.div_pos (Nat.le_of_dvd hm v.2) hp.pos)] at a
      rw [if_pos v] at e
      push_cast at e
      linear_combination c 1 * e - a
    rw [if_neg v,add_zero] at a
    rw [if_neg v,add_zero] at e
    push_cast at e
    linear_combination c 1 * e - a

theorem scaledSmul35 (c : ℂ) (F : Field31) (m : ℕ) (t : ℝ) :
    scaled31 (c • F) m t = c * scaled31 F m t := by
  unfold scaled31 four31
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (tone31 m _) c]
  rw [intervalIntegral.integral_const_mul,mul_left_comm]

end Spec

end Estimate
end MX19
