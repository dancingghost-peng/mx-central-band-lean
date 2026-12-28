import Comm39
import Best39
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

namespace Decomp39
variable (D : Decomp39)
def band (n : ℕ) (h : Bool) (i : ℕ) : Band34 U39 n h where
  k := key39 h i
  ν := D.ν i
  d := (D.B n h i).d
  φ := (D.B n h i).φ
  mem := (D.B n h i).mem
  iso := (D.B n h i).iso
  coeff := (D.B n h i).coeff
  dual _ g x := (D.B n h i).dual g x
  T := D.op n h i
  commute := D.comm n h i
  hecke p _ cp x z := D.hecke n h i p cp x z
  fricke hn x z := D.fricke hn h i x z

def resolution : Resolution34 U39 where
  maass := maass39
  block := D.band
  finite := by
    intro n sf h A
    cases h
    · exact D.count n sf A
    obtain ⟨m,r⟩ := exists_nat_gt A
    apply (Set.finite_Iio m).subset
    intro i hi
    have e : (i:ℝ) ≤ A := hi.2
    exact (show i < m by exact_mod_cast (e.trans_lt r))
  bounds := by
    intro n sf h i v
    cases h
    · exact D.bound sf i v
    exact (D.B n true i).valid v
  orth := by
    intro n sf h k i j w u e x y
    exact D.orth (h:=h) (k:=k) (i:=i) (j:=j) sf w u e x y
  resolve := by
    intro n sf h k G g ε e
    exact D.resolve sf g e
  weight := by intros;rfl
  up m p sf hp h i b x := by
    obtain ⟨y,e⟩ := D.liftUp sf hp h i b x
    exact ⟨y,fun z => (e z).symm⟩

theorem blocks : Blocks37 D.resolution where
  labels := by
    intro n sf h i j _ _ t
    cases h
    · exact D.distinct t
    exact t
  laplace := by
    intro n sf i hi x
    exact D.eqn sf i hi x

end Decomp39

end Spec
end Estimate
end MX19
