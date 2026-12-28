import Dilate42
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
def Sign42 (F : Field31) (o : Bool) : Prop :=
  ∀ u y : ℝ, 0 < y → F (-u) y = (if o then -1 else 1)*F u y

theorem Sign42.vector {o : Bool} (b : Sign42 F o) (M : ℕ) (w : ℕ → ℂ) :
    Sign42 (vector31 M.divisors w F) o := by
  intro u y hy
  unfold vector31
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have a := Nat.pos_of_mem_divisors hd
  rw [dilate31, mul_neg, b _ _ (by positivity),dilate31,mul_left_comm]

theorem Eigen37.vector42 {l : ℝ} (b : Eigen37 l (pull33 F)) (M : ℕ) (w : ℕ → ℂ) :
    Eigen37 l (pull33 (vector31 M.divisors w F)) := by
  have e : pull33 (vector31 M.divisors w F) =
      ∑ d ∈ M.divisors, (w d) • pull33 (dilate31 d F) := by
    funext z
    simp [pull33,vector31]
  rw [e]
  suffices t : ∀ D : Finset ℕ, D ⊆ M.divisors →
      Eigen37 l (∑ d ∈ D, (w d) • pull33 (dilate31 d F)) from t _ (by exact le_rfl)
  intro D
  induction D using Finset.induction_on with
  | empty => intro;rw [sum_empty];exact zeroEigen39 l
  | @insert d D hd ih =>
    intro v
    rw [sum_insert hd]
    exact ((b.dilate42 (Nat.pos_of_mem_divisors (v (mem_insert_self d D)))).smul39 _).add39
      (ih (fun i hi => v (mem_insert_of_mem hi)))

def Tags42 (s : Seeds32) : Prop :=
  ∀ {q}, Squarefree q → ∀ j, keep32 s q false j →
    Sign42 ((s q false).F j) ((s q false).odd j) ∧
      Eigen37 (1/4 + (s q false).ν j) (pull33 ((s q false).F j))

theorem Tags42.all {s : Seeds32} (a : Tags42 s) (sf : Squarefree N)
    (hi : s.live32 N false i) :
    let B := s.basis32 N false
    Sign42 (B.F i) (B.odd i) ∧ Eigen37 (1/4 + B.ν i) (pull33 (B.F i)) := by
  have hq := sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_product.mp hi.1.1).1)
  obtain ⟨p,l⟩ := a hq (key32 i) hi.2
  exact ⟨p.vector _ _,l.vector42 _ _⟩
end Spec
end Estimate
end MX19
