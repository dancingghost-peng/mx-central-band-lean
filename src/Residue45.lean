import Prime45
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

/-- Multiplication by the inverse unramified Euler factor, on coefficients. -/
structure Remove45 (a : ℕ → ℂ) (q m : ℕ) [Fact q.Prime] where
  c : Fin (m+1) → ℂ
  size : ∀ j, ‖c j‖ ≤ (2:ℝ)^m * (q:ℝ)^j.val
  euler : ∀ b : ℕ, (1:Char45 q) b * a b =
    ∑ j, c j * (if q^j.val ∣ b then a (b/q^j.val) else 0)

variable {a : ℕ → ℂ} {w : ℝ → ℝ} [hp : Fact q.Prime]
theorem Remove45.expand (P : Remove45 a q m) (S : Shift45 a w) (hn : 0 < N)
    (u : ¬ q ∣ N) :
    rowTwist45 (N:ZMod q) N a w 1 =
      2 * ∑ j, P.c j * smoothed45 a w ((N:ℝ)/(q:ℝ)^j.val) N := by
  have v : (N:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N q).mp u
  rw [rowTwist45,factorOne45 v]
  congr 1
  have t (b : ℕ) (z : ℂ) :
      (1 : Char45 q) b * (z * a b) =
        ∑ j, P.c j * (z*(if q^j.val ∣ b then a (b/q^j.val) else 0)) := by
    rw [mul_left_comm, P.euler,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [t]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, mask45 S N hn _ (pow_pos hp.out.pos _),Nat.cast_pow]

def reserve45 (m : ℕ) (C : ℝ) := 2*((m:ℝ)+1)*2^m*(3*C)
theorem Remove45.bound (P : Remove45 a q m) (S : Shift45 a w) (z : a 0 = 0)
    (hn : 0 < N) (u : ¬ q ∣ N) :
    ‖rowTwist45 (N:ZMod q) N a w 1‖ ≤ reserve45 m S.C * N := by
  have b : 1 ≤ (q:ℝ) := by exact_mod_cast hp.out.one_le
  have v := S.pos
  rw [P.expand S hn u,norm_mul,Complex.norm_ofNat]
  have each (j : Fin (m+1)) :
      ‖P.c j * smoothed45 a w ((N:ℝ)/(q:ℝ)^j.val) N‖ ≤ 2^m * (3*S.C) * N := by
    have qp : 0 < (q:ℝ) := by linarith
    have r : (N:ℝ)/(q:ℝ)^j.val ≤ N :=
      div_le_self (by positivity) (one_le_pow₀ b)
    rw [norm_mul]
    refine (mul_le_mul (P.size j) (S.linear z (by positivity) N r)
      (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum (fun j _ => each j))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,reserve45]
  push_cast
  exact le_of_eq (by ring)

end Spec
end Estimate
end MX19
