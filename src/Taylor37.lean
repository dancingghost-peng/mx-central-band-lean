import Area37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


def ratio37 (f : ℝ → ℝ) (m : ℕ) (b : ℝ) :=
  Tendsto (fun r => f r/r^m) (𝓝[>] 0) (𝓝 b)

theorem rise37 {f g : ℝ → ℝ} {m : ℕ} {b : ℝ}
    (h : ∀ r, 0 < r → HasDerivAt f (g r) r)
    (e : Tendsto f (𝓝[>] 0) (𝓝 0)) (q : ratio37 g m b) :
    ratio37 f (m+1) (b/((m:ℝ)+1)) := by
  have a : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p : Tendsto (fun r : ℝ => r^(m+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using a.pow (m+1)
  have d (r : ℝ) : HasDerivAt (fun s => s^(m+1)) (((m:ℝ)+1)*r^m) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id' r).pow (m+1)
  apply HasDerivAt.lhopital_zero_right_on_Ioo (show (0:ℝ) < 1 by norm_num)
    (fun x hx => h x hx.1) (fun x _ => d x)
    (fun x hx => by have := hx.1;positivity) e p
  unfold ratio37 at q
  apply (q.div_const ((m:ℝ)+1)).congr'
  filter_upwards with r
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem lift37 {f g : ℝ → ℝ} {m : ℕ} {b : ℝ}
    (h : ∀ r, HasDerivAt f (g r) r) (e : f 0 = 0) (q : ratio37 g m b) :
    ratio37 f (m+1) (b/((m:ℝ)+1)) := by
  have t := (h 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [e] at t
  exact rise37 (fun r _ => h r) t q

theorem coshTwo37 : ratio37 (fun t => cosh t - 1) 2 (1/2) := by
  have e : ratio37 cosh 0 1 := by
    unfold ratio37
    simpa using (Real.continuous_cosh.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have a := lift37 Real.hasDerivAt_sinh Real.sinh_zero e
  have b := lift37 (fun r => (Real.hasDerivAt_cosh r).sub_const 1) (by simp) a
  norm_num at b
  exact b

theorem coshFour37 : ratio37 (fun t => cosh t - 1 - t^2/2) 4 (1/24) := by
  have a := lift37 (fun r => (Real.hasDerivAt_sinh r).sub (hasDerivAt_id' r))
    (by simp) coshTwo37
  have t (r : ℝ) : HasDerivAt (fun s => cosh s - 1 - s^2/2) (sinh r - r) r := by
    convert! ((Real.hasDerivAt_cosh r).sub_const 1).sub (((hasDerivAt_id' r).pow 2).div_const 2)
      using 1
    norm_num
  have b := lift37 t (by simp) a
  norm_num at b
  exact b

theorem coshGT37 : Tendsto (fun t => cosh t - 1) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((Real.continuous_cosh.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))).sub_const 1
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact sub_pos.mpr (Real.one_lt_cosh.mpr (ne_of_gt ht))

end Spec
end Estimate
end MX19
