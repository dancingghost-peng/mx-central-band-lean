import Diff37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


structure Sol37 (l a : ℝ) (y : ℝ → ℝ) : Prop where
  diff : ∀ s, 0 < s → DifferentiableAt ℝ y s
  eqn : ∀ s, 0 < s → HasDerivAt (deriv y) (-l*(y s/s)/(s+2)) s
  mass : Tendsto (fun s => y s/s) (𝓝[>] 0) (𝓝 a)
  slope : Tendsto (deriv y) (𝓝[>] 0) (𝓝 a)

variable {l : ℝ} {f : ℍ → ℝ} {z : ℍ}
theorem tends37 {y : ℝ → ℝ} {a : ℝ}
    (v : Tendsto (fun s => y s/s) (𝓝[>] 0) (𝓝 a)) : Tendsto y (𝓝[>] 0) (𝓝 0) := by
  have t := v.mul (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (ne_of_gt hs)

theorem tiny37 (h : Continuous f) (z : ℍ) :
    Tendsto (fun s => M37 1 f z s/s) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' _ (tends37 (center37 h.abs z))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [norm_div,Real.norm_of_nonneg hs.le,div_le_iff₀ hs,M37,K37ind,
    integral_indicator (ball37meas _ _),B37,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((ball37int h.abs z hs).mul_const _)
  filter_upwards [ae_restrict_mem (ball37meas z s)] with w hw
  change u37 z w < s at hw
  rw [pow_one,norm_mul,Real.norm_of_nonneg (sub_pos.mpr hw).le,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (u37pos _ _)) (abs_nonneg _)

theorem solution37 (c : Continuous f) (h : momEq37 f z l) :
    Sol37 l (2*π*f z) (B37 f z) := by
  refine ⟨fun _ hs => bDiff37 c h hs,fun _ hs => ballODE37 c h hs,center37 c z,?_⟩
  have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := ((((i.add_const 1).const_mul 2).mul (center37 c z)).sub
    ((tiny37 c z).const_mul (2+l))).div (i.add_const 2) (by norm_num)
  have e : (2*((0:ℝ)+1)*(2*π*f z)-(2+l)*0)/(0+2) = 2*π*f z := by ring
  rw [e] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp only [Pi.div_apply]
  field_simp
  linear_combination -eqOne37 c h hs

end Spec
end Estimate
end MX19
