import Rect40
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
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

theorem holFirst40 (ν : ℝ) (c : Hol38 k (pull33 F)) (ev : Even k) (p : Period35 F) :
    ∃ z : ℂ, ∀ t, 0 < t → scaled31 F 1 t = z * shape31 true k ν t := by
  obtain ⟨R,g,r⟩ := c
  have a (x : ℝ) (t : ℝ) (ht : 0 < t) : F x t = (t:ℂ)^(k/2)*R (pt40 x t) :=
    r ⟨pt40 x t,ht⟩
  have b (t : ℝ) (ht : 0 < t) : R (pt40 1 t) = R (pt40 0 t) := by
    apply mul_left_cancel₀ (pow_ne_zero (k/2) (Complex.ofReal_ne_zero.mpr ht.ne'))
    rw [← a _ _ ht,← a _ _ ht]
    simpa only [zero_add] using p t ht 0
  let z := ∫ x in (0:ℝ)..1, twist40 R (pt40 x 1)
  let A := (4*π)^(((k:ℝ)-1)/2)
  have nz : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold A;positivity)
  refine ⟨z/A,?_⟩
  intro t ht
  have u : t^((k:ℝ)/2) = t^(k/2) := by
    have J : ((k/2 : ℕ) : ℝ) = (k:ℝ)/2 := by
      simpa only [Nat.cast_ofNat] using Nat.cast_div (even_iff_two_dvd.mp ev)
        (by norm_num : ((2:ℕ):ℝ) ≠ 0)
    rw [← J, Real.rpow_natCast]
  have f : scaled31 F 1 t = (t:ℂ)^(k/2)*mode40 R t := by
    simp only [scaled31,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,one_mul,div_one]
    rw [mode40,four31,four31,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [a x t ht,mul_left_comm]
  rw [f,expFour40 g b ht,shape31,if_pos rfl,u]
  change _ = z / A * (((A * t^(k/2) * Real.exp (-(2*π*t)) : ℝ):ℂ))
  push_cast
  unfold z
  field_simp

end Spec
end Estimate
end MX19
