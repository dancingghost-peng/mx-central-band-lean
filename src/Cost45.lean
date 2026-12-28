import Pair45
import Powers45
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

def totalCost45 (B : Expansion45) (A : Arch45) (m : ℕ) (σ : ℝ) :=
  cost45 m * A.cost σ * ∑' i, ‖B.c i‖ * (B.s i)^σ

variable {B : Expansion45} {A : Arch45} {σ : ℝ}
theorem totalNonneg45 (s : Fixed45 B) (A : Arch45) (m : ℕ) (σ : ℝ) :
    0 ≤ totalCost45 B A m σ := by
  obtain ⟨_,_,v⟩ := s.range
  exact mul_nonneg (mul_nonneg (costPos45 m).le (A.nonneg _))
    (tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v i).1 _))

variable [hp : Fact q.Prime] {ψ : AddChar (ZMod q) ℂ}
theorem kernelNorm45 (s : Fixed45 B) (A : Arch45) (hm : 1 ≤ m)
    (hψ : ψ ≠ 1) (D : Deligne45 m ψ) (v : ¬ q ∣ N)
    (hn : 0 < N) (hb : 0 < b) (u : 0 < σ) :
    ‖kernel45 B A m N ψ b‖ ≤
      totalCost45 B A m σ * ((q:ℝ)^exponent45 m * ((q:ℝ)^m / ((N:ℝ)*b))^σ) /
      ((N:ℝ)*b) := by
  let X := (N:ℝ)*b
  let K := (q.totient:ℝ) * (cost45 m * (q:ℝ)^exponent45 m)
  let Y := (q:ℝ)^m / X
  have xn : 0 < X := by unfold X; positivity
  have zn : 0 ≤ Y := by unfold Y; positivity
  have z : (N:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N q).mp v
  obtain ⟨_,_,bs⟩ := s.range
  have bnd (i : ℕ) : ‖pack45 B A m N ψ (b,i)‖ ≤
      K * (Y^σ * A.cost σ) * (‖B.c i‖ * B.s i ^ σ) := by
    rw [pack45,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (hyperBound45 hψ hm D z _) (norm_nonneg _))
      (A.bound u (ratioPos45 s _)) (norm_nonneg _) ?_).trans ?_
    · have l := costPos45 m
      positivity
    change K * ‖B.c i‖ * ((B.s i * Y)^σ * A.cost σ) ≤ _
    rw [Real.mul_rpow (bs i).1 zn]
    exact le_of_eq (by ring)
  have g := (s.moment u).mul_left (K * (Y^σ * A.cost σ))
  have k := Summable.of_norm_bounded g bnd
  have e := (norm_tsum_le_tsum_norm k.norm).trans (k.norm.tsum_le_tsum bnd g)
  rw [tsum_mul_left] at e
  rw [kernel45,norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right e (by positivity)).trans ?_
  have w := (tot45 q).1
  change _ / ((q.totient:ℝ)*X) ≤ totalCost45 B A m σ * ((q:ℝ)^exponent45 m * Y^σ) / X
  unfold K totalCost45
  exact le_of_eq (by field_simp)

end Spec
end Estimate
end MX19
