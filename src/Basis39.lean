import Coeff39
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

structure Basis39 (n : ℕ) (h : Bool) (i : ℕ) where
  d : ℕ
  b : Fin d → Field31
  cusp : ∀ j, b j ∈ finiteLevels38 n h (key39 h i)
  gram : ∀ j k, pet32 (μ33 n) (b j) (b k) = if j = k then 1 else 0

namespace Basis39
variable (P : Basis39 n h i)

def expand : Vec34 P.d →ₗ[ℂ] Field31 where
  toFun x := ∑ j, x j • P.b j
  map_add' := by
    intro x y
    simp [add_smul,sum_add_distrib]
  map_smul' := by
    intro r x
    simp [smul_sum,smul_smul]

theorem atLevel (j) : P.b j ∈ U39 n h (key39 h i) := by
  simpa only [finiteEq38,levelsEq38] using P.cusp j

theorem restrict (x : Vec34 P.d) :
    pull33 (P.expand x) = ∑ j, x j • pull33 (P.b j) := by
  funext z
  simp [pull33,expand,Finset.sum_apply]

theorem span (x : Vec34 P.d) : P.expand x ∈ U39 n h (key39 h i) := by
  change pull33 (P.expand x) ∈ cusp38 h (key39 h i) ∧ Autom33 n h (key39 h i) (pull33 (P.expand x))
  rw [P.restrict]
  refine ⟨(cusp38 h _).sum_mem (fun j _ => (cusp38 h _).smul_mem _ (P.atLevel j).1),?_⟩
  intro a ha z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [(P.atLevel j).2 a ha,mul_left_comm]

theorem test (sf : Squarefree n) (x : Vec34 P.d) (j : Fin P.d) :
    pet32 (μ33 n) (P.expand x) (P.b j) = x j := by
  change pet32 _ (∑ k, x k • P.b k) _ = _
  rw [sumPet39 sf univ (fun k => x k) P.b (fun i _ => P.atLevel i) (P.atLevel j)]
  simp [P.gram]

theorem isometry (x y : Vec34 P.d) :
    pet32 (μ33 n) (P.expand x) (P.expand y) = ⟪y,x⟫ := by
  by_cases sf : Squarefree n
  · change pet32 _ (∑ k, x k • P.b k) _ = _
    rw [sumPet39 sf univ (fun k => x k) P.b (fun j _ => P.atLevel j) (P.span y),
      PiLp.inner_apply]
    apply sum_congr rfl
    intro j _
    rw [← swap33,P.test sf]
    rfl
  have a : IsEmpty (Fin P.d) := by
    constructor
    intro j
    have b := P.gram j j
    rw [μ33,Ω33,pet33,region33,dif_neg sf] at b
    simp at b
  rw [μ33,Ω33,pet33,region33,dif_neg sf]
  simp [PiLp.inner_apply]

def frame : Frame39 n h i where
  d := P.d
  φ := P.expand
  member x := by rw [finiteEq38,levelsEq38];exact P.span x
  iso := P.isometry
end Basis39

end Spec
end Estimate
end MX19
