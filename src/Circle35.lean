import Rec35
import Mathlib.Analysis.Fourier.AddCircle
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

open scoped ContinuousMap
abbrev Unit35 := AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

def circ35 {f : ℝ → ℂ} (u : Function.Periodic f 1) (v : Continuous f) :
    C(Unit35, ℂ) :=
  ⟨u.lift, (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr v⟩

theorem circlePos35 {f : ℝ → ℂ} (u : Function.Periodic f 1) (v : Continuous f) (m : ℕ) :
    fourierCoeff (circ35 u v) (m:ℤ) = four31 f m := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,div_one,one_smul,four31]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [smul_eq_mul,fourier_coe_apply]
  change Complex.exp _ * f x = tone31 m x * f x
  unfold tone31
  push_cast
  congr 2
  ring

theorem circleNeg35 {f : ℝ → ℂ} (u : Function.Periodic f 1) (v : Continuous f) (m : ℕ) :
    fourierCoeff (circ35 u v) (-(m:ℤ)) = four31 (fun x => f (-x)) m := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1),neg_add_cancel,div_one,one_smul,four31]
  let G := fun x : ℝ => _root_.fourier (-(-(m:ℤ))) (x : Unit35) • circ35 u v (x : Unit35)
  have a := intervalIntegral.integral_comp_neg (a:=0) (b:=1) G
  rw [neg_zero] at a
  rw [← a]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [G]
  rw [smul_eq_mul,fourier_coe_apply]
  change Complex.exp _ * f (-x) = tone31 m x * f (-x)
  unfold tone31
  push_cast
  congr 2
  ring

theorem circleZero35 {f : ℝ → ℂ} (u : Function.Periodic f 1) (v : Continuous f)
    (pos : ∀ m, four31 f m = 0)
    (neg : ∀ m, 0 < m → four31 (fun x => f (-x)) m = 0) (x : ℝ) : f x = 0 := by
  have z : fourierCoeff (circ35 u v) = (0 : ℤ → ℂ) := by
    funext i
    cases i with
    | ofNat m => exact (circlePos35 u v m).trans (pos m)
    | negSucc m => exact (circleNeg35 u v (m+1)).trans (neg _ (Nat.succ_pos _))
  have w : Summable (fourierCoeff (circ35 u v)) := by rw [z];exact summable_zero
  have b := has_pointwise_sum_fourier_series_of_summable w (x : Unit35)
  rw [z] at b
  simp only [Pi.zero_apply,zero_smul] at b
  exact b.unique hasSum_zero

end Spec

end Estimate
end MX19
