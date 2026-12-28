import Height40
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

theorem rectangle40 {R : ℂ → ℂ} (c : ∀ z, H37 z → DifferentiableAt ℂ R z)
    (p : ∀ y : ℝ, 0 < y → R (pt40 1 y) = R (pt40 0 y)) (hy : 0 < y) :
    (∫ x in (0:ℝ)..1, R (pt40 x y)) = ∫ x in (0:ℝ)..1, R (pt40 x 1) := by
  have h (r : ℝ) (hr : r ∈ uIcc y 1) : 0 < r :=
    (lt_min hy zero_lt_one).trans_le hr.1
  have b := Complex.integral_boundary_rect_eq_zero_of_differentiableOn R
    (pt40 0 y) (pt40 1 1) (fun z hz => (c z (h _ hz.2)).differentiableWithinAt)
  have m : (∫ t in y..1, R (pt40 1 t)) = ∫ t in y..1, R (pt40 0 t) :=
    intervalIntegral.integral_congr (fun s hs => p s (h s hs))
  change (((∫ x in (0:ℝ)..1, R (x + (y:ℂ)*Complex.I)) -
    ∫ x in (0:ℝ)..1, R (x + ((1:ℝ):ℂ)*Complex.I)) +
    Complex.I • ∫ r in y..1, R (((1:ℝ):ℂ) + r*Complex.I)) -
    Complex.I • ∫ r in y..1, R (((0:ℝ):ℂ) + r*Complex.I) = 0 at b
  simp_rw [← xy40,m,add_sub_cancel_right,sub_eq_zero] at b
  exact b

def twist40 (R : ℂ → ℂ) (z : ℂ) := Complex.exp (-(2*π*Complex.I)*z) * R z

theorem valTwist40 (R : ℂ → ℂ) (x y : ℝ) :
    twist40 R (pt40 x y) =
      (Real.exp (2*π*y):ℂ) * (tone31 1 x * R (pt40 x y)) := by
  rw [twist40,← mul_assoc,Complex.ofReal_exp,tone31,← Complex.exp_add,xy40]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem periodTwist40 {R : ℂ → ℂ} (e : R (pt40 1 y) = R (pt40 0 y)) :
    twist40 R (pt40 1 y) = twist40 R (pt40 0 y) := by
  have b : tone31 1 1 = tone31 1 0 := by
    simpa only [zero_add,mul_one] using period31 (f:=fun _ => 1) (fun _ => rfl) 1 0
  rw [valTwist40,valTwist40,b,e]

theorem expFour40 {R : ℂ → ℂ} (c : ∀ z, H37 z → DifferentiableAt ℂ R z)
    (p : ∀ y : ℝ, 0 < y → R (pt40 1 y) = R (pt40 0 y)) (hy : 0 < y) :
    mode40 R y = (Real.exp (-(2*π*y)):ℂ) * (∫ x in (0:ℝ)..1, twist40 R (pt40 x 1)) := by
  have e : ∀ z, H37 z → DifferentiableAt ℂ (twist40 R) z :=
    fun z h => ((differentiableAt_const _).mul differentiableAt_id).cexp.mul (c z h)
  rw [← rectangle40 e (fun _ h => periodTwist40 (p _ h)) hy]
  simp_rw [valTwist40,intervalIntegral.integral_const_mul,← mul_assoc,← Complex.ofReal_mul,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  rfl

end Spec
end Estimate
end MX19
