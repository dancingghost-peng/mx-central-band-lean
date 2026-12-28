import ODE91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


def v0 (s t : ℝ) := t^sigma * (s/2+t)^(-sigma)
def v1 (s t : ℝ) := sigma*s/2 * (t^(sigma-1) * (s/2+t)^(-(sigma+1)))
def fluxDensity (s t : ℝ) := sigma*s/2 * R (sigma+1) s t
def U (s : ℝ) := ∫ t in Ioc (0:ℝ) 1, fluxDensity s t
variable {s t a : ℝ}

theorem dvdv (e : 0<s) (h : 0<t) : HasDerivAt (v0 s) (v1 s t) t := by
  have d := (hasDerivAt_id' t).rpow_const (p:=sigma) (Or.inr sigma_spec.1.le)
  have j := ((hasDerivAt_id' t).const_add (s/2)).rpow_const (p:=-sigma)
    (Or.inl (show s/2+t ≠ 0 by positivity))
  convert! d.mul j using 1
  simp only [v1,show -(sigma+1) = -sigma-1 by ring,Real.rpow_sub_one h.ne',
    Real.rpow_sub_one (by positivity : s/2+t ≠ 0)]
  field_simp
  ring

theorem vcont (e : 0<s) (a : ℝ) : ContinuousOn (v1 s) (Icc 0 a) := by
  intro t ht
  have h := ht.1
  exact (continuousAt_const.mul ((continuousAt_id.rpow_const
    (Or.inr (sub_nonneg.mpr sigma_spec.1.le))).mul
      (((show ContinuousAt (fun _ : ℝ => s/2) t from continuousAt_const).add continuousAt_id).rpow_const
        (Or.inl (show s/2+t ≠ 0 by positivity))))).continuousWithinAt

theorem v_int (e : 0<s) (a : ℝ) : IntegrableOn (v1 s) (Ioc 0 a) :=
  ((vcont e a).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem v_total (e : 0<s) (h : 0≤a) :
    ∫ t in Ioc (0:ℝ) a, v1 s t = (a/(s/2+a))^sigma := by
  have c : ContinuousOn (v0 s) (Icc 0 a) := by
    intro t ht
    have i := ht.1
    exact ((continuousAt_id.rpow_const (Or.inr sig.le)).mul
      (((show ContinuousAt (fun _ : ℝ => s/2) t from continuousAt_const).add continuousAt_id).rpow_const
        (Or.inl (show s/2+t ≠ 0 by positivity)))).continuousWithinAt
  rw [← intervalIntegral.integral_of_le h,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    h c (fun _ t => dvdv e t.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (v_int e _))]
  rw [v0,v0,Real.zero_rpow sig.ne',zero_mul,sub_zero,Real.div_rpow h (by positivity),
    Real.rpow_neg (by positivity)]
  exact (div_eq_mul_inv _ _).symm

theorem factor_d (h : t ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    fluxDensity s t = (1-t)^(sigma-1) * v1 s t := by
  unfold fluxDensity v1 R
  rw [Real.mul_rpow h.1.le (sub_nonneg.mpr h.2)]
  ring

theorem v_pos (e : 0<s) (h : 0≤t) : 0 ≤ v1 s t := by
  unfold v1
  have := sig
  positivity

theorem d_pos (e : 0<s) (h : t ∈ Ioc (0:ℝ) 1) : 0 ≤ fluxDensity s t := by
  rw [factor_d h]
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.2) _) (v_pos e h.1.le)

theorem dens_int (e : 0<s) : IntegrableOn (fluxDensity s) (Ioc 0 1) :=
  (R_int _ e).const_mul (sigma*s/2)

theorem flux_upper (e : 0<s) : U s ≤ (1/(s/2+1))^sigma := by
  rw [← v_total e zero_le_one]
  apply setIntegral_mono_on (dens_int e) (v_int e 1) measurableSet_Ioc
  intro t ht
  rw [factor_d ht]
  exact mul_le_of_le_one_left (v_pos e ht.1.le) (Real.rpow_le_one
    (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le) (sub_nonneg.mpr sigma_spec.1.le))

theorem low (e : 0<s) (h : a ∈ Icc (0:ℝ) 1) :
    (1-a)^(sigma-1)*(a/(s/2+a))^sigma ≤ U s := by
  have i : Ioc (0:ℝ) a ⊆ Ioc 0 1 := Ioc_subset_Ioc_right h.2
  rw [← v_total e h.1,←integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (dens_int e)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact d_pos e ht)
    (Eventually.of_forall (fun _ ht => i ht)))
  apply setIntegral_mono_on ((v_int e a).const_mul _) ((dens_int e).mono_set i) measurableSet_Ioc
  intro t ht
  rw [factor_d (i ht)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr h.2)
    (sub_le_sub_left ht.2 1) (sub_nonneg.mpr sigma_spec.1.le)) (v_pos e ht.1.le)

theorem F_eq (e : 0<s) : F s = (s/2+1)/(2*π)*U s := by
  rw [flux e,U]
  unfold fluxDensity rho
  rw [integral_const_mul]
  ring
end MX91
