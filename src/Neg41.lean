import TraceBound41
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

def high41 (m : ℕ) (R : ℂ → ℂ) (z : ℂ) :=
  Complex.exp ((m:ℂ)*z*(2*π*Complex.I)) * R z

theorem highVal41 (m : ℕ) (R : ℂ → ℂ) (x y : ℝ) :
    high41 m R (pt40 x y) =
      (Real.exp (-(m*y*(2*π))):ℂ) * (tone31 m (-x) * R (pt40 x y)) := by
  rw [high41,← mul_assoc (↑(Real.exp _) : ℂ),Complex.ofReal_exp,tone31,← Complex.exp_add,xy40]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem highPeriod41 {R : ℂ → ℂ} (m : ℕ) {y : ℝ} (p : R (pt40 1 y) = R (pt40 0 y)) :
    high41 m R (pt40 1 y) = high41 m R (pt40 0 y) := by
  have b : tone31 m (-1) = tone31 m (-0) := by
    simpa only [neg_add_cancel,neg_zero,mul_one] using
      (period31 (f:=fun _ => 1) (fun _ => rfl) m (-1)).symm
  rw [highVal41,highVal41,p,b]

theorem highZero41 (m : ℕ) (c : Chart38 true k (pull33 F)) {R : ℂ → ℂ}
    (r : ∀ z : ℍ, pull33 F z = (z.im:ℂ)^(k/2)*R z)
    (g : ∀ z, H37 z → DifferentiableAt ℂ R z)
    (p : ∀ y : ℝ, 0 < y → R (pt40 1 y) = R (pt40 0 y)) :
    (∫ x in (0:ℝ)..1, high41 m R (pt40 x 1)) = 0 := by
  let I := fun t => ∫ x in (0:ℝ)..1, high41 m R (pt40 x t)
  obtain ⟨C,h⟩ := c.fall
  have j : Tendsto I atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun y : ℝ => C/y) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' : 0 < t := by linarith
    have u (x : ℝ) (_ : x ∈ uIoc (0:ℝ) 1) : ‖high41 m R (pt40 x t)‖ ≤ C/t := by
      have b : ‖(t:ℂ)^(k/2)*R (pt40 x t)‖ ≤ C/t := by
        have w := (le_div_iff₀ ht').mpr (h ⟨pt40 x t,ht'⟩)
        rw [r] at w
        exact w
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht'] at b
      rw [highVal41,norm_mul,norm_mul,tone31,Complex.norm_exp]
      have u : (-((m:ℂ)*((-x:ℝ):ℂ))*(2*π*Complex.I)).re = 0 := by simp
      rw [u,Real.exp_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right
        ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
          (one_le_pow₀ ht)) (norm_nonneg _)).trans b
    simpa only [I,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const u
  have v : ∀ z, H37 z → DifferentiableAt ℂ (high41 m R) z := by
    intro z hz
    unfold high41
    exact DifferentiableAt.mul (by fun_prop) (g z hz)
  have a : Tendsto I atTop (𝓝 (I 1)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (rectangle40 v (fun _ e => highPeriod41 m (p _ e)) ht).symm)
  exact tendsto_nhds_unique a j

end Spec
end Estimate
end MX19
