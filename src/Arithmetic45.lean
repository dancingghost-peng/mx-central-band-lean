import Source45
import Classical44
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

structure Arithmetic45 where
  frob : Realization44
  gl : GLtwo44
  cat : Catalog44
  sym : Transfer44 gl cat
  rs : RS44 cat
  localData : ∀ (r : cat.Label), 2 ≤ cat.rank r → cat.rank r ≤ 5 →
    Nonempty (Source45 (cat.coeff r) (cat.rank r*(cat.rank r+1)/2))
  primes : PNT44

theorem Arithmetic45.bb (A : Arithmetic45) : BBInput44 A.cat := by
  intro r p J s hp _ lo hi abs
  obtain ⟨D⟩ := A.localData r lo hi
  have hm : 1 ≤ A.cat.rank r*(A.cat.rank r+1)/2 := by
    have b := Nat.mul_le_mul lo (Nat.add_le_add_right lo 1)
    omega
  exact ⟨D.factors.raw hp hm (A.cat.zero _) abs⟩

def Arithmetic45.previous (A : Arithmetic45) : Arithmetic44 :=
  ⟨A.frob,A.gl,A.cat,A.sym,A.rs,A.bb,A.primes⟩

end Spec
end Estimate
end MX19
