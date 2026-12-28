import Point91
import Green90
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX90
def cut (R d : ℝ) : ℝ := if d ≤ R then profile d else 0
def trunc (R : ℝ) (f : ℍ → ℂ) := conv (cut R) f

theorem origin (K : ℝ → ℝ) (f : ℍ → ℂ) (z : ℍ) :
    conv K f z = ∫ w, (K (dist center w) : ℂ)*f (affine z w) := by
  simpa only [one_smul] using change_frame K f z 1

theorem ca : Continuous (Function.uncurry affine) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : ℍ × ℍ => (⟨z.1.re+z.1.im*z.2.re,z.1.im*z.2.im⟩ : ℂ))
  simp_rw [show (fun z : ℍ × ℍ => (⟨z.1.re+z.1.im*z.2.re,z.1.im*z.2.im⟩ : ℂ)) =
      (fun z => (z.1.re:ℂ)+z.1.im*(z.2:ℂ)) by
    funext z;apply Complex.ext <;> simp]
  fun_prop

def Allowed (K : ℝ → ℝ) := Measurable K ∧ ∀ d, 0 ≤ K d ∧ K d ≤ profile d
theorem full : Allowed profile := ⟨profile_meas,fun d => ⟨profile_nonneg d,le_rfl⟩⟩
theorem limited (R : ℝ) : Allowed (cut R) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_id measurable_const)
    profile_meas measurable_const,fun d => ?_⟩
  unfold cut
  split <;> simp [profile_nonneg]

variable {f : ℍ → ℂ} {M : ℝ} {K : ℝ → ℝ}
theorem dom (q : Allowed K) (b : ∀ z, ‖f z‖ ≤ M) (z w : ℍ) :
    ‖(K (dist center w) : ℂ)*f (affine z w)‖ ≤ kernel center w*M := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.2 _).1]
  exact mul_le_mul (q.2 _).2 (b _) (norm_nonneg _) (kn _ _)

theorem meas (q : Allowed K) (c : Continuous f) (z : ℍ) :
    Measurable (fun w => (K (dist center w) : ℂ)*f (affine z w)) :=
  (Complex.measurable_ofReal.comp (q.1.comp (measurable_const.dist measurable_id))).mul
    (c.comp (ca.comp (continuous_const.prodMk continuous_id))).measurable

theorem cb (p : Point) (q : Allowed K) (b : ∀ z, ‖f z‖ ≤ M) (z : ℍ) :
    ‖conv K f z‖ ≤ M := by
  have e : (∫ w, kernel center w * M) = M := by rw [integral_mul_const,mass p,one_mul]
  rw [origin]
  refine le_trans ?_ e.le
  exact norm_integral_le_of_norm_le ((mass_int p center).mul_const _)
    (Eventually.of_forall (dom q b z))

theorem cc (p : Point) (q : Allowed K) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M) :
    Continuous (conv K f) := by
  rw [show conv K f = _ from funext (origin K f)]
  apply continuous_of_dominated (fun z => (meas q c z).aestronglyMeasurable)
    (fun z => Eventually.of_forall (dom q b z)) ((mass_int p center).mul_const M)
  exact Eventually.of_forall fun w =>
    continuous_const.mul (c.comp (ca.comp (continuous_id.prodMk continuous_const)))

theorem point_lim (p : Point) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M) (z : ℍ) :
    Tendsto (fun j : ℕ => trunc j f z) atTop (𝓝 (conv profile f z)) := by
  simp_rw [trunc,origin]
  apply tendsto_integral_of_dominated_convergence (fun w => kernel center w*M)
    (fun j => (meas (limited j) c z).aestronglyMeasurable)
    ((mass_int p center).mul_const M)
    (fun j => Eventually.of_forall (dom (limited j) b z))
  refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist center w))]
    with j h
  simp only [cut,if_pos h]
end MX91
