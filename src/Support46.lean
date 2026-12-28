import Finite46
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
def Bad46.support : Bad46 → Finset ℕ
  | .linear u v _ _ _ _ => u.primeFactors ∪ v.primeFactors
  | .pole p _ _ _ => {p}
  | .mul D E => D.support ∪ E.support

theorem Bad46.unit (D : Bad46) [hq : Fact q.Prime] (h : q ∉ D.support) (i : ℕ) :
    D.expand.residue q i ≠ 0 := by
  induction D generalizing i with
  | linear u v hu hv c z =>
    have a : (u:ZMod q) ≠ 0 := fun e => h (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hq.out,(ZMod.natCast_eq_zero_iff _ _).mp e,hu.ne'⟩))
    have b : (v:ZMod q) ≠ 0 := fun e => h (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hq.out,(ZMod.natCast_eq_zero_iff _ _).mp e,hv.ne'⟩))
    simp only [expand,binom46,Ring.inverse_eq_inv]
    split
    · exact mul_ne_zero a (inv_ne_zero b)
    exact one_ne_zero
  | pole p hp z hz =>
    have a : (p:ZMod q) ≠ 0 := fun e => h (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp e)))
    simp [expand,denom46,a]
  | mul D E d e =>
    exact mul_ne_zero (d (fun t => h (Finset.mem_union_left _ t)) _)
      (e (fun t => h (Finset.mem_union_right _ t)) _)

theorem distinct46 [hp : Fact q.Prime] {η : Char45 q}
    (h : (η^2).IsPrimitive) : η ≠ η⁻¹ := by
  intro eq
  have k : η^2 = 1 := by
    rw [pow_two]
    calc
      η * η = η * η⁻¹ := congrArg (η * ·) eq
      _ = 1 := mul_inv_cancel η
  rw [k] at h
  have b : (1:Char45 q).conductor = q := h
  rw [conductor_one] at b
  exact hp.out.ne_one b.symm

end Spec
end Estimate
end MX19
