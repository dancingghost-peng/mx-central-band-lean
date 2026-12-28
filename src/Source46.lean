import Classical46
import Arithmetic45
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
structure Source46 (a : ℕ → ℂ) (m : ℕ) where
  w : ℝ → ℝ
  one : w 1 = 1
  sup : ∀ x, |w x| ≤ 1
  smooth : Window46 w
  ordinary : Ordinary45 a w
  realGamma : ℂ → ℂ
  realRegular : archReg46 realGamma
  bad : List Local46
  extra : Finset ℕ
  auxiliary : ∀ (q : ℕ) [Fact q.Prime], q ∉ extra → q ∉ (product46 bad).support →
    q%4 = 3 → Auxiliary46 a m q bad realGamma

def Source46.previous (S : Source46 a m) (u : absolute44 a) : Source45 a m where
  w := S.w
  one := S.one
  sup := S.sup
  ordinary := S.ordinary
  arch := arch46 S.smooth S.realRegular
  bad := (product46 S.bad).expand
  fixed := (product46 S.bad).fixed
  excluded := S.extra ∪ (product46 S.bad).support
  away := by
    intro q h v r
    have b : q ∉ S.extra := fun t => v (Finset.mem_union_left _ t)
    have c : q ∉ (product46 S.bad).support := fun t => v (Finset.mem_union_right _ t)
    exact (S.auxiliary q b c r).place.previous u S.smooth S.realRegular

theorem Source46.unit (S : Source46 a m) (u : absolute44 a) [Fact q.Prime]
    (h : q ∉ (S.previous u).excluded) (i : ℕ) :
    (S.previous u).bad.residue q i ≠ 0 :=
  (product46 S.bad).unit (fun t => h (Finset.mem_union_right _ t)) i

structure Arithmetic46 where
  frob : Realization44
  gl : GLtwo44
  cat : Catalog44
  sym : Transfer44 gl cat
  rs : RS44 cat
  localData : ∀ (r : cat.Label), 2 ≤ cat.rank r → cat.rank r ≤ 5 →
    Nonempty (Source46 (cat.coeff r) (cat.rank r*(cat.rank r+1)/2))

theorem Arithmetic46.bb (A : Arithmetic46) : BBInput44 A.cat := by
  intro r p J s hp _ lo hi abs
  obtain ⟨D⟩ := A.localData r lo hi
  have hm : 1 ≤ A.cat.rank r*(A.cat.rank r+1)/2 := by
    have b := Nat.mul_le_mul lo (Nat.add_le_add_right lo 1)
    omega
  exact ⟨(D.previous abs).factors.raw hp hm (A.cat.zero _) abs⟩

def Arithmetic46.previous (A : Arithmetic46) (pnt : PNT44) : Arithmetic44 :=
  ⟨A.frob,A.gl,A.cat,A.sym,A.rs,A.bb,pnt⟩

end Spec
end Estimate
end MX19
