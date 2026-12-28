import Good41
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
variable {ν : ℝ} {L : ℕ → ℝ}
def powers41 (F : Field31) (p : ℕ) (t : ℝ) (m : ℕ) :=
  scaled31 F (p^m) t

theorem Source41.twoTerm (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (L p:ℂ)*powers41 F p t (m+1) = powers41 F p t (m+2)+powers41 F p t m := by
  have pp := hp.pos
  have e := u.recLaw t ht p hp (p^(m+1)) (by positivity)
  have cond : n.Coprime p ∧ p ∣ p^(m+1) :=
    ⟨(hp.coprime_iff_not_dvd.mpr v).symm,by rw [pow_succ];exact dvd_mul_left _ _⟩
  rw [if_pos cond,← pow_succ',show p^(m+1)/p = p^m by rw [pow_succ,Nat.mul_div_cancel _ pp]] at e
  exact e

theorem Source41.extract (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) {t : ℝ} (ht : 0 < t) (s : z+w = (L p:ℂ)) (r : z*w = 1) (m : ℕ) :
    powers41 F p t (m+1) - w*powers41 F p t m = z^(m+1)*scaled31 F 1 t := by
  induction m with
  | zero =>
    simp only [powers41,zero_add,pow_one,pow_zero,u.atPrime hp ht,← s]
    ring
  | succ m ih =>
    have e := u.twoTerm hp v ht m
    rw [← s] at e
    rw [pow_succ z (m+1),mul_comm (z^(m+1)),mul_assoc,← ih]
    linear_combination -e + (powers41 F p t m) * r
end Spec
end Estimate
end MX19
