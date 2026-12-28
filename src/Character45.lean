import Units44
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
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

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

abbrev Char45 (q : ℕ) := DirichletCharacter ℂ q
variable [hp : Fact q.Prime] {χ : Char45 q}

theorem primitive45 (h : χ ≠ 1) : χ.IsPrimitive :=
  ((Nat.dvd_prime hp.out).mp χ.conductor_dvd_level).resolve_left
    (mt χ.eq_one_iff_conductor_eq_one.mpr h)

theorem half45 (e : χ.Even) : χ^((q-1)/2) = 1 ∨ q%2 = 0 := by
  by_cases v : q%2 = 0
  · exact Or.inr v
  left
  apply MulChar.ext
  intro a
  have t : ((a.val)^((q-1)/2))^2 = (1:ZMod q) := by
    rw [← pow_mul,show (q-1)/2*2 = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one a.ne_zero
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
  rcases sq_eq_one_iff.mp t with k|k
  · rw [k,map_one]
  rw [k];exact e

theorem squareRoot45 (r : q%4 = 3) (e : χ.Even) (h : χ ≠ 1) :
    ∃ η : Char45 q, η.Even ∧ η.IsPrimitive ∧ η^2 = χ ∧ (η^2).IsPrimitive := by
  let η := χ^((q+1)/4)
  have sqn : η^2 = χ := by
    unfold η
    rw [← pow_mul,show (q+1)/4*2 = (q-1)/2+1 by omega,
      pow_succ,(half45 e).resolve_right (by omega),one_mul]
  refine ⟨η,?_,primitive45 (fun u => h ?_),sqn,by rw [sqn]; exact primitive45 h⟩
  · unfold DirichletCharacter.Even η
    rw [MulChar.pow_apply' χ (by omega : (q+1)/4 ≠ 0),show χ (-1) = 1 from e,one_pow]
  rw [← sqn,u,one_pow]

theorem quadratic45 (r : q%4 = 3) (u : χ ≠ 1) (s : χ^2 = 1) :
    χ.Odd ∧ (χ^2).conductor = 1 := by
  refine ⟨?_,by rw [s,conductor_one]⟩
  rcases χ.even_or_odd with h|h
  · have l := (half45 h).resolve_right (by omega)
    rw [show (q-1)/2 = 2*(q/4)+1 by omega,pow_succ,pow_mul,s,one_pow,one_mul] at l
    exact (u l).elim
  exact h

def factor45 (N : ZMod q) (χ : Char45 q) := χ N⁻¹ + χ (-N)⁻¹
theorem vanish45 {a : ZMod q} (u : χ.Odd) : factor45 a χ = 0 := by
  rw [factor45,inv_neg,u.eval_neg,add_neg_cancel]

theorem collapse45 {A : ZMod q} (v : A ≠ 0) (x : ZMod q) :
    ∑ χ : Char45 q, factor45 A χ * χ x =
      (if A = x then (q.totient:ℂ) else 0) + (if -A = x then (q.totient:ℂ) else 0) := by
  simp only [factor45,add_mul,sum_add_distrib]
  rw [sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr v),
    sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr v))]

end Spec
end Estimate
end MX19
