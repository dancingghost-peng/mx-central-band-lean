import Approx91
import Sym91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f : ℍ → ℂ} {M : ℝ} {K : ℝ → ℝ}

def output (sf : Squarefree n) (p : Point) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (q : Allowed K) : H n :=
  let _ := finite sf
  (MemLp.of_bound (cc p q c b).aestronglyMeasurable M (Eventually.of_forall (cb p q b))
    (p:=2) (μ:=area43 n)).toLp _

theorem output_ae (sf : Squarefree n) (p : Point) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (q : Allowed K) : (output sf p c b q : ℍ → ℂ) =ᵐ[area43 n] conv K f := by
  unfold output
  exact MemLp.coeFn_toLp _

theorem limit_L2 (sf : Squarefree n) (p : Point) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun j : ℕ => output sf p c b (limited j)) atTop (𝓝 (output sf p c b full)) := by
  let _ := finite sf
  let F (j : ℕ) (z : ℍ) := ‖trunc j f z - conv profile f z‖^2
  have h : Tendsto (fun j => ∫ z, F j z ∂area43 n) atTop (𝓝 (∫ _ : ℍ, (0:ℝ) ∂area43 n)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (M+M)^2)
    · exact fun j => (((cc p (limited j) c b).sub (cc p full c b)).norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · refine fun j => Eventually.of_forall fun z => ?_
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (cb p (limited j) b z) (cb p full b z))) _
    · refine Eventually.of_forall fun z => ?_
      simpa [F] using (((point_lim p c b z).sub (tendsto_const_nhds (x:=conv profile f z))).norm.pow 2)
  rw [integral_zero] at h
  have t := h.sqrt
  rw [Real.sqrt_zero] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply t.congr'
  refine Eventually.of_forall fun j => ?_
  have e := (Lp.coeFn_sub _ _).trans ((output_ae sf p c b (limited j)).sub
    (output_ae sf p c b full))
  change Real.sqrt (∫ z in region33 n, ‖(conv (cut j) f - conv profile f) z‖^2) = _
  rw [error43 e,Real.sqrt_sq (norm_nonneg _)]

theorem full_eq (sf : Squarefree n) (p : Point) (d : Local n) (c : Continuous f)
    (b : ∀ z, ‖f z‖ ≤ M) (a : Autom33 n false 0 f) (x : H n)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    output sf p c b full = resolvent43 (ambient sf d).J x :=
  identify sf p d x _ a c ⟨M,b⟩ e (output_ae sf p c b full)
end MX91
