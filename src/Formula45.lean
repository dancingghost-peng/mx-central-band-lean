import Pair45
import Residue45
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
def principal45 (a : ℕ → ℂ) (w : ℝ → ℝ) (q N : ℕ) [Fact q.Prime] :=
  rowTwist45 (N:ZMod q) N a w 1 / ((q.totient:ℂ)*N)
variable {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
  {A : Arch45} {ψ : AddChar (ZMod q) ℂ}

theorem formula45 (s : Fixed45 B) (u : absolute44 a) (fe : TwistedFE45 a w m B A ψ)
    (r : q%4 = 3) (hn : 0 < N) (v : ¬ q ∣ N) :
    orbital44 N q a w = (N:ℂ)*(principal45 a w q N +
       ∑' b, star (a b)*kernel45 B A m N ψ b) := by
  have t := (tot45 q).2.2
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ t
  rw [splitRow45 r v,twistedSum45 s u fe r hn v,principal45,← mul_assoc,mul_add,
    mul_div_cancel₀ _ (mul_ne_zero t h)]

theorem pole45 (S : Shift45 a w) (P : Remove45 a q m) (z : a 0 = 0)
    (hn : 0 < N) (v : ¬ q ∣ N) :
    ‖principal45 a w q N‖ ≤ reserve45 m S.C / ((q:ℝ)-1) := by
  rw [principal45,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    ← (tot45 q).2.1]
  refine (div_le_div_of_nonneg_right (P.bound S z hn v) (by positivity)).trans ?_
  exact le_of_eq (mul_div_mul_right _ _ (by positivity : (N:ℝ) ≠ 0))

/-- q is an auxiliary prime beyond the fixed exceptional set. -/
structure Away45 (a : ℕ → ℂ) (w : ℝ → ℝ) (m q : ℕ) [Fact q.Prime]
    (B : Expansion45) (A : Arch45) where
  psi : AddChar (ZMod q) ℂ
  ne : psi ≠ 1
  kl : Deligne45 m psi
  prime : Remove45 a q m
  reflect : TwistedFE45 a w m B A psi

end Spec
end Estimate
end MX19
