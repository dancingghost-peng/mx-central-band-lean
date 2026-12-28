import Raw45
import Ordinary45
import Euler45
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

/-- Local and analytic inputs at one unramified auxiliary prime. -/
structure GoodPlace45 (a : ℕ → ℂ) (w : ℝ → ℝ) (m q : ℕ) [Fact q.Prime]
    (B : Expansion45) (A : Arch45) where
  phase : ℂ
  unitary : ‖phase‖ = 1
  psi : AddChar (ZMod q) ℂ
  nontrivial : psi ≠ 1
  kl : Deligne45 m psi
  euler : Euler45 a q m
  reflect : TwistedFE45 a w m B (A.rotate phase) psi

/-- Fixed incomplete coefficients and local data. The same excluded set
applies throughout the auxiliary-prime average. -/
structure Source45 (a : ℕ → ℂ) (m : ℕ) where
  w : ℝ → ℝ
  one : w 1 = 1
  sup : ∀ x, |w x| ≤ 1
  ordinary : Ordinary45 a w
  arch : Arch45
  bad : Expansion45
  fixed : Fixed45 bad
  excluded : Finset ℕ
  away : ∀ (q : ℕ) [Fact q.Prime], q ∉ excluded → q%4 = 3 →
    GoodPlace45 a w m q bad arch

theorem outside45 (S : Finset ℕ) (h : S.sup id + 1 ≤ q) : q ∉ S := by
  intro e
  have u : q ≤ S.sup id := Finset.le_sup (f:=id) e
  omega

def Source45.factors {a : ℕ → ℂ} (S : Source45 a m) : Factors45 a m where
  w := S.w
  one := S.one
  sup := S.sup
  ordinary := S.ordinary.shift
  arch := S.arch
  bad := S.bad
  fixed := S.fixed
  threshold := S.excluded.sup id + 1
  away := by
    intro q h t r
    let D := S.away q (outside45 _ t) r
    exact ⟨D.phase,D.unitary,D.psi,D.nontrivial,D.kl,D.euler.remove,D.reflect⟩

end Spec
end Estimate
end MX19
