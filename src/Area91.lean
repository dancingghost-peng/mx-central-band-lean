import Disk91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {s : ℝ} {f g : ℍ → ℝ} {z : ℍ}

theorem const_lim {u : ℝ → ℝ} {a : ℝ} (d : ∀ s, 0 < s → HasDerivAt u 0 s)
    (h : Tendsto u (𝓝[>] 0) (𝓝 a)) (e : 0<s) : u s = a := by
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv) ht e

theorem area (z : ℍ) (e : 0<s) : B37 (fun _ => 1) z s = 2*π*s := by
  let o : ℂ → ℝ := fun _ => 1
  have h : moment (fun _ => 1) (fun _ => 0) z := by
    have i : laplace37 o = fun _ => 0 := by
      funext x
      have v (t : ℂ) : partial37 t o = fun _ => 0 := by funext y;simp [partial37,o]
      unfold laplace37
      rw [v 1, v Complex.I]
      simp [partial37]
    have j := general (f:=o) (fun _ _ => contDiffAt_const) continuous_const
      (by rw [i];exact continuous_const) z
    rw [i] at j
    exact j
  have u (t : ℝ) (ht : 0<t) : deriv (B37 (fun _ => 1) z) t = 2*π := by
    refine const_lim (fun v hv => ?_) (by simpa using slope continuous_const continuous_const h) ht
    simpa only [B37,integral_zero,zero_div,neg_zero] using
      inhomogeneous continuous_const continuous_const h hv
  apply sub_eq_zero.mp
  apply const_lim (u:=fun t => B37 (fun _ => 1) z t - 2*π*t) _ _ e
  · intro t ht
    have j := (MX91.diff continuous_const continuous_const h ht).hasDerivAt
    rw [u t ht] at j
    simpa only [mul_one,sub_self] using! j.sub ((hasDerivAt_id' t).const_mul (2*π))
  · have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tends37 (center37 (f:=fun _ => 1) continuous_const z)).sub (i.const_mul (2*π))

variable {M : ℝ}

theorem disk_cost (_c : Continuous f) (b : ∀ w, |f w| ≤ M) (z : ℍ) (e : 0<s) :
    ‖B37 f z s‖ ≤ M*(2*π)*s := by
  rw [mul_assoc,← area z e,B37,B37,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((ball37int continuous_const z e).const_mul _)
  filter_upwards with w
  simpa using b w

theorem grow (c : Continuous f) (b : ∀ w, |f w| ≤ M) (z : ℍ)
    {a r : ℝ} (ha : 0<a) (hr : a≤r) :
    |B37 f z r - B37 f z a| ≤ M*(2*π)*(r-a) := by
  have ht := ha.trans_le hr
  have sub : ball37 z a ⊆ ball37 z r := fun _ hw => lt_of_lt_of_le hw hr
  have eq (v : ℍ → ℝ) (d : Continuous v) :
      B37 v z r - B37 v z a = ∫ w in ball37 z r \ ball37 z a, v w := by
    rw [B37,B37,setIntegral_sdiff (ball37meas _ _) (ball37int d z ht) sub]
  rw [eq f c,mul_assoc, mul_sub,← area z ht,← area z ha,eq _ continuous_const,
      ← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (((ball37int continuous_const z ht).mono_set
    sdiff_subset).const_mul _)
  filter_upwards with w
  simpa using b w

theorem derivative_cost (c : Continuous f) (b : ∀ w, |f w| ≤ M) (z : ℍ) (e : 0<s) :
    ‖deriv (B37 f z) s‖ ≤ M*(2*π) := by
  have h := (abs_nonneg _).trans (b z)
  let L : NNReal := ⟨M*(2*π),by positivity⟩
  apply norm_deriv_le_of_lipschitzOn (C:=L) (Ioi_mem_nhds e)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha r hr
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total r a with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact grow c b z hr ht
  · rw [abs_sub_comm,abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact grow c b z ha ht
end MX91
