import Flux91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


theorem F_pos {s : ℝ} (e : 0<s) : 0 ≤ F s := by
  rw [F_eq e]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc (fun _ => d_pos e))

theorem D_pos {s : ℝ} (e : 0<s) : 0 ≤ D s := by
  exact nonneg_of_mul_nonneg_right (F_pos e) (by positivity : 0<s*(s+2))

theorem unit_mass : Tendsto U (𝓝[>] 0) (𝓝 1) := by
  let L (s : ℝ) := (1-sqrt s)^(sigma-1) * (1/(sqrt s/2+1))^sigma
  have lc : ContinuousAt L 0 := by
    have a := sub_pos.mpr sigma_spec.1
    have b := sig
    unfold L
    fun_prop (disch := norm_num <;> positivity)
  have l : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    simpa [show L 0 = 1 by simp [L]] using (lc.continuousWithinAt (s:=Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have a := hs.1
    have b := sqrt_pos.2 a
    have j : sqrt s ∈ Icc (0:ℝ) 1 := ⟨b.le,by simpa using sqrt_le_sqrt hs.2.le⟩
    have i := low a j
    have h : sqrt s / (s/2+sqrt s) = 1 / (sqrt s/2+1) := by
      field_simp
      nlinarith [sq_sqrt a.le]
    rw [h] at i
    exact i
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0<s at hs
  exact (flux_upper hs).trans (Real.rpow_le_one (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) sig.le)

theorem source : Tendsto F (𝓝[>] 0) (𝓝 (1/(2*π))) := by
  have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := (((i.div_const 2).add_const 1).div_const (2*π)).mul unit_mass
  rw [zero_div,zero_add,mul_one] at t
  exact t.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (F_eq hs).symm)

theorem half_top : Tendsto (fun x : ℝ => x/2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

theorem far : Tendsto F atTop (𝓝 0) := by
  have i : Tendsto (fun x : ℝ => x/2+1) atTop atTop := by
    apply tendsto_atTop_mono _ half_top
    intro x
    linarith
  have q := ((tendsto_rpow_neg_atTop (sub_pos.mpr sigma_spec.1)).comp i).div_const (2*π)
  rw [zero_div] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact F_pos hs
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [F_eq hs]
  apply (mul_le_mul_of_nonneg_left (flux_upper hs) (by positivity : 0≤(s/2+1)/(2*π))).trans
  change _ ≤ (s/2+1)^(-(sigma-1))/(2*π)
  rw [Real.rpow_neg (by positivity),Real.rpow_sub_one (by positivity),
    Real.div_rpow zero_le_one (by positivity),Real.one_rpow]
  exact le_of_eq (by field_simp)
end MX91
