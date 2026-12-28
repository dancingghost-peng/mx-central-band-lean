import Mellin45
import Bad45
import Kernel44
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

abbrev Entry45 := ℕ × ℕ
def ratio45 (B : Expansion45) (m q N : ℕ) (r : Entry45) :=
  B.s r.2 * ((q:ℝ)^m / ((N:ℝ)*r.1))
def term45 (a : ℕ → ℂ) (B : Expansion45) (r : Entry45) :=
  star (a r.1) / (r.1:ℂ) * B.c r.2

variable {a : ℕ → ℂ} {B : Expansion45}
theorem ratioPos45 (u : Fixed45 B) (r : Entry45) : 0 ≤ ratio45 B m q N r := by
  obtain ⟨_,_,v⟩ := u.range
  exact mul_nonneg (v _).1 (by positivity)

theorem majorLine45 (u : Fixed45 B) (e : absolute44 a) (m q N : ℕ) :
    Summable fun r => ‖term45 a B r‖ * ratio45 B m q N r := by
  have v := e 2 (by norm_num)
  have t := (u.moment (show (0:ℝ)<1 by norm_num))
  obtain ⟨_,_,w⟩ := u.range
  have z := v.mul_of_nonneg t (fun i => by dsimp; positivity) (fun i =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (w i).1 _))
  refine (z.mul_right ((q:ℝ)^m/N)).congr ?_
  intro r
  simp only [term45,ratio45,norm_mul,norm_div,norm_star,Complex.norm_natCast,
    Real.rpow_one,Real.rpow_two]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {f : Entry45 → ℂ} {x : Entry45 → ℝ}
theorem swap45 (A : Arch45) (hx : ∀ r, 0 ≤ x r)
    (s : Summable fun r => ‖f r‖ * x r) :
    Summable (fun r => f r * A.W (x r)) ∧
    (∫ t : ℝ, ∑' r, f r * A.atom (x r) t) = ∑' r, f r * A.W (x r) := by
  have h (r : Entry45) : Integrable (fun t => f r * A.atom (x r) t) :=
    (A.atomInt (hx r)).const_mul _
  have b : Summable (fun r => ∫ t : ℝ, ‖f r * A.atom (x r) t‖) := by
    refine (s.mul_right (A.cost 1)).congr ?_
    intro r
    simp_rw [norm_mul,A.atomNorm (hx r),integral_const_mul]
    unfold Arch45.cost
    ring
  have t (r : Entry45) :
      (∫ z, f r * A.atom (x r) z) = f r * A.W (x r) := by
    rw [integral_const_mul,A.atomEq (hx r)]
  have e := hasSum_integral_of_summable_integral_norm h b
  simp only [t] at e
  exact ⟨e.summable,e.tsum_eq.symm⟩

end Spec
end Estimate
end MX19
