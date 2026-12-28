import Classics42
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
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
variable {B : Surface31 N h}

theorem Dr42.move {C α : ℝ} {a : Columns42 B} (d : Dr42 a C α)
    (a' : Columns42 B) : Dr42 a' C α := by
  intro U L u l I J index win b
  have hJ : J = window31 L := Finset.ext fun n => (win n).trans (window31_mem l).symm
  subst J
  refine le_trans (le_of_eq ?_) (d U L u l I _ index win b)
  refine sum_congr rfl fun i hi => ?_
  have f := ((index i).mp hi).1
  rw [a'.column f l,a.column f l]

theorem BK314_42.move {B : Surface31 N false} {a : Columns42 B} {W : Lines42 N}
    (k : BK314_42 a W) (sf : Squarefree N)
    (a' : Columns42 B) (W' : Lines42 N) : BK314_42 a' W' := by
  intro h hh x y hx hy
  obtain ⟨z,hz,e⟩ := k h hh x y hx hy
  refine ⟨z,hz,?_⟩
  rw [direct_line42 sf] at e ⊢
  simp_rw [forward_eq42 a h hx hy] at e
  simp_rw [forward_eq42 a' h hx hy]
  exact e

theorem BK319_42.move {b : ∀ h, Columns42 (s.basis32 N h)} {W : Lines42 N}
    (k : BK319_42 s N sg b W) (sf : Squarefree N)
    (b' : ∀ h, Columns42 (s.basis32 N h)) (W' : Lines42 N) :
    BK319_42 s N sg b' W' := by
  intro H hh x y hx hy
  obtain ⟨z,hz,e⟩ := k H hh x y hx hy
  refine ⟨z,hz,?_⟩
  rw [direct_line42 sf] at e ⊢
  refine Eq.trans (congrArg (fun u : ℂ => u + _) ?_) e
  apply tsum_congr
  intro v
  rw [discrete_eq42 _ v.property.1 hx hy,discrete_eq42 _ v.property.1 hx hy]

def fixedLine42 (N : ℕ) : Lines42 N where
  phase _ _ := 1
  unit _ _ := norm_one
  other _ _ _ _ _ := 0

def fixedCols42 (s : Seeds32) (N : ℕ) (h : Bool) :=
  canonical42 (s.basis32 N h)

structure OnTable42 (s : Seeds32) : Prop where
  sieve : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N →
    ∀ h, Dr42 (fixedCols42 s N h) C α
  positive : ∀ N, Squarefree N → BK314_42 (fixedCols42 s N false) (fixedLine42 N)
  reverse : ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 →
    BK319_42 s N sg (fixedCols42 s N) (fixedLine42 N)

theorem References42.onTable (R : References42) (A : Ready42 s) : OnTable42 s where
  sieve α v := by
    obtain ⟨C,d⟩ := R.drappeau α v
    refine ⟨C,fun N sf h => ?_⟩
    obtain ⟨a,h⟩ := d s A N sf h
    exact h.move _
  positive N sf := by
    obtain ⟨a,W,t⟩ := R.forward s A N sf
    exact t.move sf _ _
  reverse N sf sg hs := by
    obtain ⟨a,W,t⟩ := R.backward s A N sf sg hs
    exact t.move sf _ _
end Spec
end Estimate
end MX19
