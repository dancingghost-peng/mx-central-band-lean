import LocalPower41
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
def hits41 (R : Finset ℕ) (Q b : ℕ) :=
  R.filter fun q => b^2 ≡ (Q^8)^2 [MOD q]

theorem hitDiag41 (R : Finset ℕ) (Q : ℕ) : hits41 R Q (Q^8) = R := by
  exact filter_true_of_mem (fun _ _ => Nat.ModEq.refl _)

theorem hitOff41 {R : Finset ℕ} {Q b : ℕ} (u : 4 < Q)
    (pr : ∀ q ∈ R, Nat.Prime q ∧ Q ≤ q)
    (cut : b ≤ 2*Q^8) (off : b ≠ Q^8) : (hits41 R Q b).card ≤ 16 := by
  have small (z t : ℕ) (lt : z < t) (w : t ≤ 4*Q^16)
      (h : ∀ q ∈ hits41 R Q b, z ≡ t [MOD q]) : (hits41 R Q b).card ≤ 16 := by
    have p (q : ℕ) (v : q ∈ hits41 R Q b) := pr q (mem_filter.mp v).1
    have d := Finset.prod_primes_dvd (s:=hits41 R Q b) (t-z)
      (fun q v => (p q v).1.prime)
      (fun q v => (Nat.modEq_iff_dvd' lt.le).mp (h q v))
    have l : Q^(hits41 R Q b).card ≤ ∏ q ∈ hits41 R Q b, q := by
      rw [← prod_const]
      exact prod_le_prod' (fun q v => (p q v).2)
    have upper : t-z < Q^17 := by
      have e : 4*Q^16 < Q^17 := by
        rw [pow_succ Q 16,mul_comm (Q^16)]
        exact Nat.mul_lt_mul_of_pos_right u (by positivity)
      omega
    have e := (Nat.pow_lt_pow_iff_right (by omega : 1 < Q)).mp
      (lt_of_le_of_lt (l.trans (Nat.le_of_dvd (by omega) d)) upper)
    omega
  have h (q : ℕ) (v : q ∈ hits41 R Q b) : b^2 ≡ (Q^8)^2 [MOD q] := (mem_filter.mp v).2
  rcases lt_or_gt_of_ne off with l|l
  · exact small _ _ (Nat.pow_lt_pow_left l (by decide : 2 ≠ 0))
      (by rw [← pow_mul];norm_num;omega) h
  exact small _ _ (Nat.pow_lt_pow_left l (by decide : 2 ≠ 0))
    ((Nat.pow_le_pow_left cut 2).trans (by ring_nf;exact le_rfl)) (fun q v => (h q v).symm)
end Spec
end Estimate
end MX19
