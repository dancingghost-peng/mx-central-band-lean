import Finite46
import Inverse46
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
theorem dualPiece46 [Fact q.Prime] (a : ℕ → ℂ) (χ : Char45 q) (s : ℂ) {b : ℕ} (hb : 0 < b) :
    Lterm46 (fun j => star (a j)) χ⁻¹ (1-s) b =
      χ ((b:ZMod q)⁻¹) * (star (a b)/(b:ℂ)) * mon46 b s := by
  have h : 0 < (b:ℝ) := by positivity
  have u : mon46 b (-(1-s)) = (b:ℂ)⁻¹ * mon46 b s := by
    rw [monCpow46 h,monCpow46 h,show -(1-s) = -1+s by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h.ne'),Complex.cpow_neg,Complex.cpow_one]
    push_cast
    rfl
  rw [Lterm46,u,MulChar.inv_apply,Ring.inverse_eq_inv]
  ring

theorem ratioMon46 (x : ℝ) (hx : 0 < x) (s : ℂ) (hn : 0 < N) (hb : 0 < b)
    (m : ℕ) (q : ℕ) (hq : 0 < q) :
    mon46 (x*((q:ℝ)^m/(N*b))) (-s) =
      mon46 x (-s) * (mon46 ((q:ℝ)^m) (-s) * (mon46 N s * mon46 b s)) := by
  rw [div_eq_mul_inv,monTimes46 hx (by positivity),monTimes46 (by positivity) (by positivity),
    monInverse46,neg_neg,monTimes46 (by positivity) (by positivity)]

theorem atomMatch46 [Fact q.Prime] (a : ℕ → ℂ) (D : Bad46) (χ : Char45 q) (ψ : AddChar (ZMod q) ℂ)
    (m : ℕ) (hn : 0 < N) (s : ℂ) (r : Entry45) :
    (gaussSum χ ψ ^ m * mon46 ((q:ℝ)^m) (-s) * mon46 N s) *
      (Lterm46 (fun j => star (a j)) χ⁻¹ (1-s) r.1 * localTerm46 D.expand χ s r.2) =
    spec45 a m D.expand ψ χ r * mon46 (ratio45 D.expand m q N r) (-s) := by
  obtain ⟨b,i⟩ := r
  by_cases z : b = 0
  · simp [z,spec45,term45,Lterm46,MulChar.map_zero]
  have hq := (Fact.out : q.Prime).pos
  simp only [spec45,multiplier45,slot45,term45,ratio45,localTerm46,map_mul]
  rw [ratioMon46 _ (D.pos i) s hn (Nat.pos_of_ne_zero z) m q hq,
      dualPiece46 a χ s (Nat.pos_of_ne_zero z)]
  ring

end Spec
end Estimate
end MX19
