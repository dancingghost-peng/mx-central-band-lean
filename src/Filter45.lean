import Character45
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

variable [hp : Fact q.Prime]
def twists45 (q : ℕ) := (Finset.univ : Finset (Char45 q)).erase 1
def rowTwist45 (A : ZMod q) (N : ℕ) (a : ℕ → ℂ) (w : ℝ → ℝ) (χ : Char45 q) :=
  factor45 A χ *
    (∑ b ∈ Finset.range (2*N+1), χ (b:ZMod q) * ((w (((b:ℝ)/N)^2):ℂ) * a b))

theorem signPair45 (r : q%4 = 3) (h : ¬ q ∣ N) (b : ℕ) :
    ∑ χ : Char45 q, factor45 (N:ZMod q) χ * χ (b:ZMod q) =
      (q.totient:ℂ)*units44 q b N := by
  have v : (N:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N q).mp h
  have diff : -(N:ZMod q) ≠ N := by
    intro u
    have t : (2:ZMod q)*N = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero];exact u
    have m : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp
      (by simpa using (mul_eq_zero.mp t).resolve_right v)
    have := Nat.le_of_dvd (by decide : 0 < 2) m
    omega
  have e : b^2 ≡ N^2 [MOD q] ↔ (N:ZMod q) = b ∨ -(N:ZMod q) = b := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,eq_comm,sq_eq_sq_iff_eq_or_eq_neg]
    exact or_congr Iff.rfl (by rw [neg_eq_iff_eq_neg])
  rw [collapse45 v,unitsEq44 hp.out r h]
  simp only [e]
  by_cases a : (N:ZMod q) = b
  · rw [← a];simp [diff]
  by_cases z : -(N:ZMod q) = b <;> simp [a,z]

theorem splitRow45 (r : q%4 = 3) (h : ¬ q ∣ N) (a : ℕ → ℂ) (w : ℝ → ℝ) :
    (q.totient:ℂ)*orbital44 N q a w = rowTwist45 N N a w (1 : Char45 q) +
      ∑ χ ∈ twists45 q, rowTwist45 (N:ZMod q) N a w χ := by
  rw [twists45,add_comm,Finset.sum_erase_add _ _ (mem_univ _)]
  simp only [rowTwist45,Finset.mul_sum]
  rw [Finset.sum_comm,orbital44,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,← Finset.sum_mul,signPair45 r h b]

theorem factorOne45 {A : ZMod q} (v : A ≠ 0) : factor45 A 1 = 2 := by
  rw [factor45,MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero v)),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr v))),one_add_one_eq_two]

theorem tot45 (q : ℕ) [u : Fact q.Prime] :
    0 < (q.totient:ℝ) ∧ (q.totient:ℝ) = (q:ℝ)-1 ∧ (q.totient:ℂ) ≠ 0 := by
  have h := u.out.one_lt
  rw [Nat.totient_prime u.out, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have : (1:ℝ) < q := by exact_mod_cast h
  have g : 0 < q-1 := by omega
  exact ⟨by linarith,rfl,by exact_mod_cast g.ne'⟩

end Spec
end Estimate
end MX19
