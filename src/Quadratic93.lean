import Final92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem quad {a b : α → ℝ} (i : Integrable a μ) (j : Integrable b μ)
    {v : α → ℂ} (h : ∀ t : ℝ, 0≤t → ∀ᵐ z ∂μ, 2*t*‖v z‖ ≤ t^2*a z+b z)
    {A : ℝ} (pos : 0<A) (m : (∫ z, a z ∂μ) ≤ A) :
    ‖∫ z, v z ∂μ‖^2 ≤ A * ∫ z, b z ∂μ := by
  let N := ‖∫ z, v z ∂μ‖
  let t := N/A
  have p : 0 ≤ t := div_nonneg (norm_nonneg _) pos.le
  have u : 2*t*N ≤ t^2*A+∫ z, b z ∂μ := by
    have q := norm_integral_le_of_norm_le (((i.const_mul (t^2)).add j))
      (f:=fun z => ((2*t:ℝ):ℂ)*v z) (by
        filter_upwards [h t p] with z hz
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        exact hz)
    simp only [Pi.add_apply] at q
    rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      integral_add (i.const_mul _) j,integral_const_mul] at q
    exact q.trans (by gcongr)
  have d : t*A=N := div_mul_cancel₀ _ pos.ne'
  change N^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right u pos.le,congrArg (fun r : ℝ => r^2) d,
    congrArg (fun r : ℝ => r*N) d]

theorem weighted {a : α → ℝ} (i : Integrable a μ) (p : ∀ z, 0≤a z)
    {f : α → ℂ} (j : Integrable (fun z => a z * ‖f z‖^2) μ)
    {A : ℝ} (pos : 0<A) (m : (∫ z, a z ∂μ) ≤ A) :
    ‖∫ z, (a z:ℂ)*f z ∂μ‖^2 ≤ A * ∫ z, a z*‖f z‖^2 ∂μ := by
  refine quad i j (fun t _ => Eventually.of_forall fun z => ?_) pos m
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (p z)]
  nlinarith [mul_nonneg (p z) (sq_nonneg (t-‖f z‖))]
end MX93
