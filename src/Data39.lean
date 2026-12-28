import Basis39
import Lin39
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

theorem Basis39.eigen (P : Basis39 n false i) {l : ℝ}
    (a : ∀ j, Eigen37 l (pull33 (P.b j))) (x : Vec34 P.d) :
    Eigen37 l (pull33 (P.expand x)) := by
  rw [P.restrict]
  suffices e : ∀ t : Finset (Fin P.d), Eigen37 l (∑ j ∈ t, x j • pull33 (P.b j)) from e univ
  intro t
  induction t using Finset.induction_on with
  | empty => rw [sum_empty];exact zeroEigen39 l
  | @insert j t hj ih => rw [sum_insert hj];exact ((a j).smul39 _).add39 ih

/- One vector at a time. No action, inter-block pairing or projection data. -/
structure Discrete39 where
  E : ∀ n h i, Basis39 n h i
  ν : ℕ → ℝ
  distinct : Function.Injective ν
  count : ∀ n, Squarefree n → ∀ A : ℝ, {i | (E n false i).d ≠ 0 ∧ ν i ≤ A^2}.Finite
  bound : ∀ {n}, Squarefree n → ∀ i, (E n false i).d ≠ 0 → -(7/64)^2 ≤ ν i
  pde : ∀ {n}, Squarefree n → ∀ i j, Eigen37 (1/4+ν i) (pull33 ((E n false i).b j))
  dense : ∀ {n}, Squarefree n → ∀ {h k G}, G ∈ finiteLevels38 n h k →
    ∀ ε : ℝ, 0 < ε → ∃ (t : Finset ℕ) (c : ∀ i, Fin (E n h i).d → ℂ),
    (∀ i ∈ t, fits39 h i k) ∧
    (∫ z in region33 n, ‖pull33 G z -
        ∑ i ∈ t, ∑ j, c i j * pull33 ((E n h i).b j) z‖^2) < ε

def Discrete39.decomp (A : Discrete39) : Decomp39 where
  B n h i := (A.E n h i).frame
  ν := A.ν
  distinct := A.distinct
  count := A.count
  bound := A.bound
  eqn sf i _ := (A.E _ false i).eigen (A.pde sf i)
  dense := by
    intro n sf h k G g ε he
    obtain ⟨t,c,w,b⟩ := A.dense sf g ε he
    refine ⟨t,fun i => WithLp.toLp 2 (c i),w,?_⟩
    have m (i : ℕ) (z : ℍ) :
        pull33 ((A.E n h i).frame.φ (WithLp.toLp 2 (c i))) z =
        ∑ j, c i j * pull33 ((A.E n h i).b j) z := by
      change pull33 ((A.E n h i).expand (WithLp.toLp 2 (c i))) z = _
      rw [Basis39.restrict]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [m]
    exact b

end Spec
end Estimate
end MX19
