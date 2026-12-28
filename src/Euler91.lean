import Radius91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

def R (a s t : ℝ) := (t*(1-t))^(sigma-1) * (s/2+t)^(-a)
def rho (a s : ℝ) := ∫ t in Ioc (0:ℝ) 1, R a s t
variable {s t : ℝ}

theorem sig : 0 < sigma := zero_lt_one.trans sigma_spec.1
theorem k_rho (e : 0<s) : k s = rho sigma s / (4*π) := by
  unfold k profile rho r37
  rw [cosh_arcosh (by linarith),show (1+s)-1=s by ring,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have := ht.1
  simp only [R,div_eq_mul_inv]
  rw [Real.rpow_neg (by positivity : 0 ≤ s * 2⁻¹ + t)]

theorem R_cont (a : ℝ) (e : 0<s) : ContinuousOn (R a s) (Icc 0 1) := by
  intro t ht
  have j := ht.1
  have h := sub_pos.mpr sigma_spec.1
  exact (((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).rpow_const
    (Or.inr h.le)).mul (((show ContinuousAt (fun _ : ℝ => s/2) t from continuousAt_const).add continuousAt_id).rpow_const
    (Or.inl (show s/2+t ≠ 0 by positivity)))).continuousWithinAt

theorem R_int (a : ℝ) (e : 0<s) : IntegrableOn (R a s) (Ioc 0 1) :=
  ((R_cont a e).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem R_diff (a : ℝ) (e : 0<s) (ht : 0≤t) :
    HasDerivAt (fun v => R a v t) ((-a/2)*R (a+1) s t) s := by
  have d := (((hasDerivAt_id' s).div_const 2).add_const t).rpow_const
    (p:=-a) (Or.inl (show s/2+t ≠ 0 by positivity))
  convert! d.const_mul ((t*(1-t))^(sigma-1)) using 1
  rw [R,show -(a+1) = -a-1 by ring]
  ring

theorem rho_diff (a : ℝ) (ha : 0<a) (e : 0<s) :
    HasDerivAt (rho a) ((-a/2)*rho (a+1) s) s := by
  let m := volume.restrict (Ioc (0:ℝ) 1)
  let g (x t : ℝ) := (-a/2)*R (a+1) x t
  have p := half_pos e
  have h (x : ℝ) (hx : 0<x) : Integrable (g x) m := (R_int _ hx).const_mul _
  have b : ∀ᵐ t ∂m, ∀ x ∈ Ioi (s/2), ‖g x t‖ ≤ ‖g (s/2) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro x hx
    have y := ht.1
    have z := p.trans hx
    unfold g R
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg
      (Real.rpow_nonneg (by positivity : 0≤x/2+t) _), Real.norm_of_nonneg
      (Real.rpow_nonneg (by positivity : 0≤s/2/2+t) _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    change s/2 < x at hx
    linarith
  have q := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=m) (F:=R a) (F':=g) (Ioi_mem_nhds (half_lt_self e))
    (by filter_upwards [Ioi_mem_nhds e] with x hx;exact (R_int a hx).aestronglyMeasurable)
    (R_int _ e) (h s e).aestronglyMeasurable b (h _ p).norm
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact fun x hx => R_diff a (p.trans hx) ht.1.le)
  have d := q.2
  unfold g at d
  rw [integral_const_mul] at d
  exact d
end MX91
