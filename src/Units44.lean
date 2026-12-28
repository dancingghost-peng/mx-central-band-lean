import Good41
import Mathlib.NumberTheory.LegendreSymbol.Basic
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
/-- The surviving rational S-units have both signs. -/
def units44 (q b N : ℕ) : ℂ :=
  (if b^2 ≡ N^2 [MOD q] then 1 else 0) +
  (if (b : ZMod q)^2 = -(N : ZMod q)^2 then 1 else 0)

theorem unitsEq44 (hq : q.Prime) (mod4 : q % 4 = 3) {N : ℕ}
    (u : ¬ q ∣ N) (b : ℕ) :
    units44 q b N = if b^2 ≡ N^2 [MOD q] then 1 else 0 := by
  let : Fact q.Prime := ⟨hq⟩
  have ne : (N : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N q).mp u
  have bad : (b : ZMod q)^2 ≠ -(N : ZMod q)^2 := by
    intro h
    have sqn : IsSquare (-1 : ZMod q) := by
      refine ⟨b / (N:ZMod q),?_⟩
      rw [← sq,div_pow,h,neg_div,div_self (pow_ne_zero _ ne)]
    exact FiniteField.isSquare_neg_one_iff.mp sqn (by rw [ZMod.card,mod4])
  simp [units44,bad]

def orbital44 (N q : ℕ) (a : ℕ → ℂ) (w : ℝ → ℝ) :=
  ∑ b ∈ Finset.range (2*N+1),
    units44 q b N * (w (((b:ℝ)/N)^2) : ℂ) * a b

theorem orbitalEq44 (hq : q.Prime) (mod4 : q % 4 = 3) (u : ¬ q ∣ m)
    (a : ℕ → ℂ) (w : ℝ → ℝ) :
    orbital44 (m^8) q a w =
      row41 m q a (fun b => w (((b:ℝ)/(m:ℝ)^8)^2)) := by
  unfold orbital44 row41
  apply sum_congr rfl
  intro b _
  rw [unitsEq44 hq mod4 (fun e => u (hq.dvd_of_dvd_pow e)),Nat.cast_pow]
  split <;> simp

end Spec
end Estimate
end MX19
