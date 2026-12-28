import Raw35
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

namespace polynomial36
variable (x y : ℂ)

theorem right (a : ℕ) : coeff31 x y (a+1) = y * coeff31 x y a + x^(a+1) := by
  rw [coeff31,coeff31,sum_range_succ,Finset.mul_sum]
  simp only [Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have t := mem_range.mp hj
  rw [show a+1-j=a-j+1 by omega,pow_succ]
  ring

theorem left (a : ℕ) : coeff31 x y (a+1) = x * coeff31 x y a + y^(a+1) := by
  rw [coeff31,coeff31,sum_range_succ',Finset.mul_sum]
  simp only [Nat.add_sub_add_right,pow_zero,one_mul,Nat.sub_zero]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  rw [pow_succ];ring

theorem step (a b : ℕ) : coeff31 x y (a+1) * coeff31 x y (b+1) =
    coeff31 x y ((a+1)+(b+1)) + x*y*(coeff31 x y a * coeff31 x y b) := by
  have e : coeff31 x y ((a+1)+(b+1)) =
      y^(a+1) * coeff31 x y (b+1) + x^(b+2) * coeff31 x y a := by
    unfold coeff31
    rw [show (a+1)+(b+1)+1=(b+2)+(a+1) by omega,sum_range_add,mul_sum,mul_sum]
    congr 1
    · refine sum_congr rfl ?_
      intro j hj
      have := mem_range.mp hj
      rw [show a+1+(b+1)-j=(a+1)+(b+1-j) by omega,pow_add]
      ring
    · refine sum_congr rfl ?_
      intro j _
      rw [show (a+1)+(b+1)-(b+2+j)=a-j by omega,pow_add]
      ring
  rw [e,left x y a,right x y b,show b+2=b+1+1 by rfl,pow_succ x (b+1)]
  ring

theorem product (a b : ℕ) :
    coeff31 x y a * coeff31 x y b =
    ∑ j ∈ range (min a b + 1), (x*y)^j * coeff31 x y (a-j+(b-j)) := by
  induction a generalizing b with
  | zero => simp [coeff31]
  | succ a ih =>
    cases b with
    | zero => simp [coeff31]
    | succ b =>
      rw [step,show min (a+1) (b+1) = min a b + 1 by omega,
        sum_range_succ',ih,mul_sum,add_comm (coeff31 _ _ _)]
      simp only [Nat.sub_zero,pow_zero,one_mul,Nat.add_sub_add_right]
      congr 1
      refine sum_congr rfl ?_
      intro j _
      rw [pow_succ];ring

theorem real (l d : ℝ) (u : x+y = l) (w : x*y = d) (r : ℕ) :
    ∃ z : ℝ, coeff31 x y r = z := by
  induction r using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp [coeff31]⟩
  | one => exact ⟨l,by rw [left,← u];simp [coeff31]⟩
  | more r a b =>
    obtain ⟨v,hv⟩ := a
    obtain ⟨z,hz⟩ := b
    refine ⟨l*z-d*v,?_⟩
    push_cast
    rw [← u,← w,← hz,← hv,right x y (r+1),right x y r,pow_succ x (r+1)]
    ring
end polynomial36

end Spec

end Estimate
end MX19
