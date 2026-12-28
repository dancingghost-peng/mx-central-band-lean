import Quadratic93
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

variable {R : ℝ} {f d : ℝ → ℂ}

theorem sq_int (c : Continuous f) (p : 0 < R) :
    ‖∫ t in (0:ℝ)..R, f t‖^2 ≤ R * ∫ t in (0:ℝ)..R, ‖f t‖^2 := by
  rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le p.le]
  simpa using weighted (μ:=volume.restrict (Ioc (0:ℝ) R)) (f:=f) (a:=fun _ => 1)
    (integrableOn_const (by simp)) (fun _ => zero_le_one)
    (by simp only [one_mul];exact (c.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    p (by simp [Measure.real,Real.volume_Ioc,p.le])
theorem sq_avg (c : Continuous f) (p : 1 ≤ R) :
    ‖(∫ t in (0:ℝ)..R, f t)/(R:ℂ)‖^2 ≤ ∫ t in (0:ℝ)..R, ‖f t‖^2 := by
  have b := lt_of_lt_of_le zero_lt_one p
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,div_pow,div_le_iff₀ (by positivity)]
  exact (sq_int c b).trans (by rw [mul_comm];gcongr;exact intervalIntegral.integral_nonneg b.le (fun _ _ => sq_nonneg _);nlinarith)

theorem interval_gap (p : 0 < R) (c : Continuous f) (b : Continuous d)
    (h : ∀ t, HasDerivAt f (d t) t) :
    ‖f 0 - (∫ t in (0:ℝ)..R, f t) / (R:ℂ)‖^2 ≤ R * ∫ t in (0:ℝ)..R, ‖d t‖^2 := by
  let A := ∫ t in (0:ℝ)..R, ‖d t‖^2
  have q : 0 ≤ A := intervalIntegral.integral_nonneg p.le (fun _ _ => sq_nonneg _)
  have v (t : ℝ) (a : t ∈ Ioc (0:ℝ) R) :
      ‖f 0-f t‖ ≤ √(R*A) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),norm_sub_rev,
      ←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (b.intervalIntegrable 0 t)]
    apply (sq_int b a.1).trans
    have i : (∫ x in (0:ℝ)..t, ‖d x‖^2) ≤ A := by
      unfold A
      rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le a.1.le]
      exact setIntegral_mono_set ((b.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun x hx => ⟨hx.1,hx.2.trans a.2⟩)
    nlinarith [a.2,mul_le_mul_of_nonneg_left i a.1.le]
  have u := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => f 0-f t) (a:=(0:ℝ)) (b:=R) (C:=√(R*A))
    (by rw [uIoc_of_le p.le];exact v)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,abs_of_pos p,Complex.real_smul] at u
  have e : (R:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [←mul_div_cancel_left₀ (f 0) e,←sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
  refine le_trans (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p).mpr ?_) 2) (Real.sq_sqrt (by positivity : 0≤R*A)).le
  nlinarith
end MX93
