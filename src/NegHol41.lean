import Neg41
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
variable {T a b r s : ℝ} {z w : ℂ}

theorem negHol41 (m : ℕ) (c : Chart38 true k (pull33 F)) (p : Period35 F)
    {y : ℝ} (hy : 0 < y) : four31 (fun x => F (-x) y) m = 0 := by
  obtain ⟨R,g,r⟩ := c.hol rfl
  have a (x : ℝ) (t : ℝ) (ht : 0 < t) : F x t = (t:ℂ)^(k/2)*R (pt40 x t) :=
    r ⟨pt40 x t,ht⟩
  have b (t : ℝ) (ht : 0 < t) : R (pt40 1 t) = R (pt40 0 t) := by
    apply mul_left_cancel₀ (pow_ne_zero (k/2) (Complex.ofReal_ne_zero.mpr ht.ne'))
    rw [← a _ _ ht,← a _ _ ht]
    simpa only [zero_add] using p t ht 0
  have v : ∀ z, H37 z → DifferentiableAt ℂ (high41 m R) z := by
    intro z hz
    unfold high41
    exact DifferentiableAt.mul (by fun_prop) (g z hz)
  have u := (rectangle40 v (fun _ e => highPeriod41 m (b _ e)) hy).trans (highZero41 m c r g b)
  simp_rw [highVal41,intervalIntegral.integral_const_mul] at u
  have j := (mul_eq_zero.mp u).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have per : Function.Periodic (fun x => F (-x) y) 1 := by
    intro x
    have t := p y hy (-(x+1))
    rw [show -(x+1)+1 = -x by ring] at t
    exact t.symm
  let L := fun x => tone31 m x * F (-x) y
  have e := (period31 per m).intervalIntegral_add_eq (-1) 0
  simp only [zero_add,neg_add_cancel] at e
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=1) L
  rw [neg_zero] at h
  change (∫ x in (0:ℝ)..1, L x) = 0
  rw [← e,← h]
  unfold L
  simp_rw [neg_neg,a _ _ hy,mul_left_comm (tone31 m _) _,intervalIntegral.integral_const_mul,j,mul_zero]

end Spec
end Estimate
end MX19
