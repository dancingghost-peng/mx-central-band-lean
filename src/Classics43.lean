import Invariant43
import Mean43
import Number43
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
/-- Classical cusp decay, for an individual L² eigenfunction with zero means.
No uniform bound in the eigenvalue or the level is used. -/
def Decay43 (n : ℕ) : Prop :=
  ∀ {f : ℍ → ℂ} {l : ℝ}, Autom33 n false 0 f → MemLp f 2 (area43 n) →
    Continuous f → Eigen37 l f →
    (∀ a : G33, ∀ {y : ℝ} (hy : 0 < y),
      (∫ x in (0:ℝ)..n, line38 (Slash33 false 0 a f) hy x) = 0) →
    ∀ a : G33, ∃ C T : ℝ, ∀ z : ℍ, T ≤ z.im →
        ‖Slash33 false 0 a f z‖ ≤ C / z.im^2

structure AtLevel43 {n : ℕ} (sf : Squarefree n) where
  domain : Ambient43 sf
  stable : domain.Stable
  ends : Truncate43 domain.j
  boxes : Boxes43 n
  rapid : Decay43 n

namespace AtLevel43
variable {sf : Squarefree n} (a : AtLevel43 sf)
theorem representative (u : a.domain.V) (l : ℝ) (w : weak43 a.domain.j u l) :
    ∃ f : ℍ → ℂ, ((a.domain.j u).val : ℍ → ℂ) =ᵐ[area43 n] f ∧ Regular43 n l f := by
  obtain ⟨f,e,b,c,r,i⟩ := a.domain.elliptic u.val l
    (a.domain.weakFull (a.domain.reduces a.stable) w)
  have m : ∀ z : G33, ∀ {y : ℝ} (hy : 0 < y),
      (∫ x in (0:ℝ)..n, line38 (Slash33 false 0 z f) hy x) = 0 :=
    fun z _ hy => a.boxes.zero (sf:=sf) (x:=a.domain.J u.val) u.property b c e z hy
  have q : MemLp f 2 (area43 n) := (Lp.memLp _).ae_eq e
  exact ⟨f,e,b,c,a.rapid b q c ⟨r.pde,i.pde⟩ m,m,r,i⟩

def energy : Energy43 sf where
  V := a.domain.V
  j := a.domain.j
  dense := a.domain.denseCusp (a.domain.reduces a.stable)
  localData := a.ends
  degenerate u h f := a.domain.degenerate u.val h f
  elliptic := a.representative
end AtLevel43

/-- Classical inputs, one energy domain for each level. -/
structure Foundations43 : Prop where
  level : ∀ n : ℕ, ∀ sf : Squarefree n, Nonempty (AtLevel43 sf)
  kim : Kim43
  valence : Valence43

namespace Foundations43
variable (L : Foundations43)

def levels : AllEnergy43 := fun n sf => (Classical.choice (L.level n sf)).energy

def table : Directory43 := numbered43 L.levels L.kim L.valence

def spectral : Discrete39 := L.table.discrete

include L in
theorem supplies : Nonempty Discrete39 := ⟨L.spectral⟩
end Foundations43

end Spec
end Estimate
end MX19
