import Formula45
import Kernel45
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

def Arch45.rotate (A : Arch45) (c : ℂ) : Arch45 where
  W y := c * A.W y
  H σ t := c * A.H σ t
  int σ h := (A.int σ h).const_mul c
  lines σ h x u := by
    rw [A.lines σ h x u]
    simp_rw [mul_assoc c (A.H σ _),integral_const_mul]
    ring

theorem Arch45.rotateCost (A : Arch45) {c : ℂ} (h : ‖c‖ = 1) (σ : ℝ) :
    (A.rotate c).cost σ = A.cost σ := by
  simp [Arch45.cost,rotate,h]

theorem rotateBudget45 (B : Expansion45) (A : Arch45)
    {c : ℂ} (h : ‖c‖ = 1) (m : ℕ) (δ : ℝ) :
    budget45 B (A.rotate c) m δ = budget45 B A m δ := by
  simp only [budget45,totalCost45,Arch45.rotateCost _ h]

/-- The unramified determinant at the varying auxiliary prime is allowed
to contribute a unit scalar independent of the twisting character. -/
structure Place45 (a : ℕ → ℂ) (w : ℝ → ℝ) (m q : ℕ) [Fact q.Prime]
    (B : Expansion45) (A : Arch45) where
  phase : ℂ
  unitary : ‖phase‖ = 1
  data : Away45 a w m q B (A.rotate phase)

structure Factors45 (a : ℕ → ℂ) (m : ℕ) where
  w : ℝ → ℝ
  one : w 1 = 1
  sup : ∀ x, |w x| ≤ 1
  ordinary : Shift45 a w
  arch : Arch45
  bad : Expansion45
  fixed : Fixed45 bad
  threshold : ℕ
  away : ∀ (q : ℕ) [Fact q.Prime], threshold ≤ q → q%4 = 3 → Place45 a w m q bad arch

variable {a : ℕ → ℂ}
def Factors45.dualKernel (S : Factors45 a m) (N q b : ℕ) : ℂ :=
  if e : q.Prime ∧ S.threshold ≤ q ∧ q%4 = 3 then
    let _ : Fact q.Prime := ⟨e.1⟩
    let z := S.away q e.2.1 e.2.2
    kernel45 S.bad (S.arch.rotate z.phase) m N z.data.psi b
  else 0

def R45 (a : ℕ → ℂ) (w : ℝ → ℝ) (N q : ℕ) : ℂ :=
  if e : q.Prime then
    let _ : Fact q.Prime := ⟨e⟩
    principal45 a w q N
  else 0

theorem avoid45 (hp : p.Prime) (hq : q.Prime) (ne : q ≠ p) (l : ℕ) : ¬ q ∣ p^l :=
  fun d => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d))

end Spec
end Estimate
end MX19
