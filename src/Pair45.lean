import Twist45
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

variable [Fact q.Prime]
def pack45 (B : Expansion45) (A : Arch45) (m N : ℕ) (ψ : AddChar (ZMod q) ℂ)
    (r : Entry45) :=
  hyper45 m ψ N (slot45 B q r) * B.c r.2 * A.W (ratio45 B m q N r)

def kernel45 (B : Expansion45) (A : Arch45) (m N : ℕ) (ψ : AddChar (ZMod q) ℂ) (b : ℕ) :=
  (∑' i, pack45 B A m N ψ (b,i)) / ((q.totient:ℂ) * ((N:ℂ)*b))

variable {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
  {A : Arch45} {ψ : AddChar (ZMod q) ℂ}
theorem twistedSum45 (s : Fixed45 B) (u : absolute44 a) (fe : TwistedFE45 a w m B A ψ)
    (r : q%4 = 3) (hn : 0 < N) (v : ¬ q ∣ N) :
    ∑ χ ∈ twists45 q, rowTwist45 (N:ZMod q) N a w χ =
    (q.totient:ℂ) * N * ∑' b, star (a b) * kernel45 B A m N ψ b := by
  let f := fun (χ : Char45 q) (j : Entry45) =>
    factor45 (N:ZMod q) χ * (spec45 a m B ψ χ j * A.W (ratio45 B m q N j))
  have e (χ : Char45 q) (_ : χ ∈ twists45 q) : Summable (f χ) :=
    (swapTwist45 s u N m A ψ χ).1.mul_left _
  have z : Summable (fun j => ∑ χ ∈ twists45 q, f χ j) := summable_sum e
  have t : ∑ χ ∈ twists45 q, rowTwist45 (N:ZMod q) N a w χ =
      ∑ χ ∈ twists45 q, ∑' j, f χ j := by
    apply sum_congr rfl
    intro χ h
    rw [rowEval45 s u fe r hn v χ h]
    exact tsum_mul_left.symm
  rw [t,← Summable.tsum_finsetSum e,z.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro b
  rw [kernel45,div_eq_mul_inv,← tsum_mul_right,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold pack45 hyper45
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro χ _
  have g := (tot45 q).2.2
  have y : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [f,spec45,multiplier45,term45,div_eq_mul_inv,mul_inv_rev]
  by_cases l : b = 0
  · simp [l]
  field_simp

end Spec
end Estimate
end MX19
