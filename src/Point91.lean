import Plane91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

/-- Plane Green formula only. No group, L² space on a quotient, or adjoint occurs. -/
def Point : Prop :=
  ∀ f : ℍ → ℂ, Continuous f → Continuous (lap f) →
    (∀ z : ℂ, 0<z.im → ContDiffAt ℝ 2 (coord37 f Complex.re) z ∧
      ContDiffAt ℝ 2 (coord37 f Complex.im) z) →
    (∃ C : ℝ, ∀ z, ‖f z‖ + ‖lap f z‖ ≤ C) → ∀ z,
    conv profile (f+lap f) z = f z

theorem flat (P : ℂ → ℝ) (z : ℂ) (h : 0 < z.im) :
    coord37 (fun _ => 1) P =ᶠ[𝓝 z] fun _ => P 1 := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with y hy
  rw [coord37,dif_pos hy]

theorem lap_one : lap (fun _ => 1) = 0 := by
  have a (P : ℂ → ℝ) (z : ℍ) (t : ℂ) :
      partial37 t (partial37 t (coord37 (fun _ => 1) P)) z = 0 := by
    have v : partial37 t (coord37 (fun _ => 1) P) =ᶠ[𝓝 (z:ℂ)] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr (flat P z z.im_pos)] with y hy
      rw [partial37,Filter.EventuallyEq.fderiv_eq hy]
      simp
    rw [partial37,Filter.EventuallyEq.fderiv_eq v]
    simp
  funext z
  apply Complex.ext <;> simp [lap,laplace37,a]

theorem mass (p : Point) (z : ℍ) : (∫ w, kernel z w) = 1 := by
  have c (P : ℂ → ℝ) (z : ℂ) (h : 0 < z.im) : ContDiffAt ℝ 2 (coord37 (fun _ => 1) P) z :=
    contDiffAt_const.congr_of_eventuallyEq (flat P z h)
  have t := p (fun _ => 1) continuous_const (by rw [lap_one];exact continuous_const)
    (fun w h => ⟨c _ w h,c _ w h⟩) ⟨1,by simp [lap_one]⟩ z
  apply Complex.ofReal_injective
  simpa [conv,lap_one,integral_complex_ofReal,kernel] using t

theorem mass_int (p : Point) (z : ℍ) : Integrable (kernel z) := by
  by_contra e
  exact one_ne_zero ((mass p z).symm.trans (integral_undef e))

theorem kn (z w : ℍ) : 0 ≤ kernel z w := profile_nonneg _

theorem probe_eq (p : Point) (q : Probe n) (z : ℍ) :
    conv profile q.shifted z = q.f z :=
  p q.f q.cont q.lcont (fun w h => ⟨(q.smooth w h).1.of_le (WithTop.coe_le_coe.mpr le_top),
    (q.smooth w h).2.of_le (WithTop.coe_le_coe.mpr le_top)⟩) q.bound z

theorem prob_bound (p : Point) (f : ℍ → ℂ) (M : ℝ) (h : ∀ z, ‖f z‖ ≤ M) (z : ℍ) :
    ‖conv profile f z‖ ≤ M := by
  have e : (∫ w, kernel z w * M) = M := by rw [integral_mul_const,mass p,one_mul]
  refine le_trans ?_ e.le
  apply norm_integral_le_of_norm_le ((mass_int p z).mul_const _)
  refine Eventually.of_forall fun w => ?_
  change ‖(kernel z w : ℂ) * f w‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kn z w)]
  exact mul_le_mul_of_nonneg_left (h _) (kn z w)
end MX91
