import Act92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

def bump (j : ℕ) : Bump :=
  ⟨1/((j:ℝ)+1)/2,1/((j:ℝ)+1),by positivity,by exact half_lt_self (by positivity)⟩
theorem shrinks : Tendsto (fun j => (bump j).rOut) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun j => (bump j).rOut_pos⟩
theorem rad_small : Tendsto (fun j => rad (bump j)) atTop (𝓝 0) := r37zero.comp shrinks

def massB (b : Bump) := ∫ w : ℍ, kernel b MX91.center w
theorem row_support (b : Bump) (z : ℍ) : HasCompactSupport (fun w : ℍ => kernel b z w) := by
  rw [←row];exact compact_row b z
theorem row_int (b : Bump) (z : ℍ) : Integrable (fun w : ℍ => kernel b z w) :=
  (row_cont b z).integrable_of_hasCompactSupport (row_support b z)
theorem mass_pos (b : Bump) : 0 < massB b := by
  let := open36
  apply integral_pos_of_integrable_nonneg_nonzero (x:=MX91.center) (row_cont b MX91.center)
    (row_int b MX91.center) (fun _ => b.nonneg)
  have j : b 0 = 1 := b.eventuallyEq_one.self_of_nhds
  simp [kernel_eq,u37,j]
theorem mass_eq (b : Bump) (z : ℍ) : (∫ w : ℍ, kernel b z w) = massB b := by
  have h (f : ℍ → ℝ) : (∫ w, f (affine z w)) = ∫ w, f w := by
    rw [frame]
    exact (measurePreserving_smul (mat z) (volume : Measure ℍ)).integral_comp
      (measurableEmbedding_const_smul (mat z)) f
  rw [←h]
  apply integral_congr_ae
  filter_upwards with w
  have d : dist (affine z w) z = dist w MX91.center := by
    simpa only [affine_center] using (affine_iso z).dist_eq w MX91.center
  simp only [kernel_eq,u37,d]

variable {p : ℍ → ℝ}
def avg (j : ℕ) (p : ℍ → ℝ) (z : ℍ) := act (bump j) p z/massB (bump j)
theorem avg_bound (j : ℕ) (z : ℍ) {M : ℝ} (h : ∀ w, dist w z < rad (bump j) → ‖p w‖ ≤ M) :
    ‖avg j p z‖ ≤ M := by
  let b := bump j
  have a : ‖act b p z‖ ≤ ∫ w : ℍ, kernel b z w*M := by
    rw [act_eq]
    apply norm_integral_le_of_norm_le ((row_int b z).mul_const M)
    filter_upwards with w
    by_cases e : kernel b z w = 0
    · simp [e]
    have l : 0 ≤ kernel b z w := b.nonneg
    rw [norm_mul,Real.norm_of_nonneg l]
    exact mul_le_mul_of_nonneg_left (h w (kernel_ne b e)) l
  rw [integral_mul_const,mass_eq,mul_comm] at a
  rw [avg,norm_div,Real.norm_of_nonneg (mass_pos _).le,div_le_iff₀ (mass_pos _)]
  exact a

theorem normalized (c : Continuous p) (z : ℍ) :
    Tendsto (fun j => avg j p z) atTop (𝓝 (p z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,r⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=z)) (ε/2) (by positivity)
  filter_upwards [rad_small.eventually (gt_mem_nhds hd)] with j hj
  let b := bump j
  have t : avg j (fun w => p w-p z) z = avg j p z-p z := by
    have i : Integrable (fun w : ℍ => kernel b z w*p w) volume := ((row_cont b z).mul c).integrable_of_hasCompactSupport ((row_support b z).mul_right (f':=p))
    simp only [avg,act_eq,mul_sub]
    rw [integral_sub i ((row_int b z).mul_const _),integral_mul_const,mass_eq,sub_div,
      mul_div_cancel_left₀ _ (mass_pos _).ne']
  rw [dist_eq_norm,←t]
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact avg_bound _ _ fun w hw => by simpa [dist_eq_norm] using (r (lt_trans hw hj)).le
end MX92
