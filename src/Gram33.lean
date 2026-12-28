import Eigen33
import Dense33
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

theorem initial33 {r p d : ℕ} (hp : p.Prime) (cp : Nat.Coprime r p)
    (hd : d ∣ r) (b : Bool) : bit32 (next33 b p*d) p = b := by
  have u := hp.coprime_iff_not_dvd.mp (cp.symm.of_dvd_right hd)
  cases b <;> simp [bit32,next33,u]

theorem staybit33 {l p : ℕ} (hl : l.Prime) (ne : l ≠ p) (hp : p.Prime)
    (b : Bool) (d : ℕ) : bit32 (next33 b p*d) l = bit32 d l := by
  cases b
  · simp [next33]
  simp [next33,bit32,hl.dvd_mul,show ¬l ∣ p from
    fun t => ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp t)]

theorem gramstep33 {r p d e : ℕ} (sf : Squarefree (r*p)) (hp : p.Prime)
    (hd : d ∣ r) (he : e ∣ r) (b c : Bool) (B : ℕ → ℝ) :
    gram32 B (r*p) (next33 b p*d) (next33 c p*e) =
      gram32 B r d e * (if b=c then 1 else B p) := by
  have cp := Nat.coprime_of_squarefree_mul sf
  unfold gram32
  rw [Nat.primeFactors_mul (left33 sf).ne_zero hp.ne_zero,prod_union cp.disjoint_primeFactors,
    hp.primeFactors,Finset.prod_singleton,initial33 hp cp hd,initial33 hp cp he]
  congr 1
  apply prod_congr rfl
  intro l hl
  have ne : l ≠ p := by
    rintro rfl
    exact (hp.coprime_iff_not_dvd.mp cp.symm) (Nat.dvd_of_mem_primeFactors hl)
  have a := Nat.prime_of_mem_primeFactors hl
  rw [staybit33 a ne hp,staybit33 a ne hp]

variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

theorem primegram33 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) {l : ℝ} (ef : Eigen33 p F l)
    (eg : Eigen33 p G l) (b c : Bool) :
    pet32 (μ33 (n*p)) (dilate31 (next33 b p) F) (dilate31 (next33 c p) G) =
     ((p:ℂ)+1) * pet32 (μ33 n) F G * ((if b=c then 1 else overlap31 p l : ℝ):ℂ) := by
  have t : ((p:ℂ)+1) * pet32 (μ33 n) F G * (overlap31 p l:ℂ) =
      ((Real.sqrt p * l:ℝ):ℂ)*pet32 (μ33 n) F G := by
    unfold overlap31
    push_cast
    have ne : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (show p+1 ≠ 0 by omega)
    field_simp
  cases b <;> cases c <;> simp only [next33,Bool.false_eq_true,Bool.true_eq_false,
    if_false,if_true,dilone33,Complex.ofReal_one,mul_one]
  · exact fixed33 a sf f g
  · rw [t,← swap33 _ F (dilate31 p G),mixed33 a sf g f eg,star_mul,swap33]
    simp [mul_comm]
  · rw [t,mixed33 a sf f g ef]
  exact shift33 a sf f g

end Spec

end Estimate
end MX19
