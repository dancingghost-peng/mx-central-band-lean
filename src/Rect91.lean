import Core91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {s t : ℝ}
def rect (n : ℕ) (s t : ℝ) : Set Domain32 := Ioc (0:ℝ) n ×ˢ Ioc (exp s) (exp t)
def zone (n : ℕ) (s t : ℝ) := xy33 ⁻¹' rect n s t
def up (s : ℝ) (v : Domain32) : ℍ :=
  point38 v.1 (lt_of_lt_of_le (Real.exp_pos s) (le_max_left _ v.2))

theorem upc (s : ℝ) : Continuous (up s) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun v : ℝ × ℝ => (⟨v.1,max (exp s) v.2⟩:ℂ))
  rw [show (fun v : ℝ × ℝ => (⟨v.1,max (exp s) v.2⟩:ℂ)) =
    (fun v => (v.1:ℂ)+↑(max (exp s) v.2)*Complex.I) by funext v;apply Complex.ext <;> simp]
  fun_prop

theorem back {z : ℍ} (h : z ∈ zone n s t) : up s (xy33 z) = z := by
  have l : exp s ≤ z.im := h.2.1.le
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [xy33,up,point38,l]

theorem rect_image (n : ℕ) (s t : ℝ) : xy33 '' zone n s t = rect n s t := by
  apply Set.Subset.antisymm (image_preimage_subset _ _)
  intro v hv
  have l : exp s ≤ v.2 := hv.2.1.le
  have e : xy33 (up s v) = v := by simp [up,xy33,point38,l]
  exact ⟨_,show up s v ∈ zone n s t by rw [zone,mem_preimage,e];exact hv,e⟩

def density (s : ℝ) (f : ℍ → ℂ) (v : Domain32) :=
  ((max (exp s) v.2)⁻¹ : ℝ) • f (up s v)

theorem flat_rect (n : ℕ) (s t : ℝ) (f : ℍ → ℂ) :
    (∫ z in zone n s t, (z.im:ℂ)*f z) = ∫ v in rect n s t, density s f v := by
  let g (v : Domain32) := (v.2:ℂ)*f (up s v)
  have e := (transport33 (zone n s t)).integral_comp embed33 g
  rw [rect_image,hyp32,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (embed33.measurable (measurableSet_Ioc.prod measurableSet_Ioc) :
      MeasurableSet (zone n s t))] with z hz
    simp only [g,back hz]
    rfl
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc :
    MeasurableSet (rect n s t))] with v hv
  have l : exp s < v.2 := hv.2.1
  have y := (exp_pos s).trans l
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [g,density,max_eq_right l.le,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_inv]
  field_simp

theorem vertical (n : ℕ) (e : s ≤ t) {f : ℍ → ℂ} (c : Continuous f) :
    (∫ v in rect n s t, density s f v) = ∫ u in s..t, horo43 n f u := by
  have d : Continuous (density s f) :=
    (show Continuous (fun y : Domain32 => (max (exp s) y.2)⁻¹) from
      (continuous_const.max continuous_snd).inv₀ fun y =>
       (lt_of_lt_of_le (exp_pos s) (le_max_left _ _)).ne').smul (c.comp (upc s))
  have a : IntegrableOn (density s f) (rect n s t) :=
    (d.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [rect,Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm _ (by
    rw [IntegrableOn,rect,Measure.volume_eq_prod,←Measure.prod_restrict] at a;exact a)]
  let H (y : ℝ) := ∫ x in (0:ℝ)..n, density s f (x,y)
  have ch : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun y x => density s f (x,y)) (d.comp continuous_swap) 0 n
  have b := intervalIntegral.integral_deriv_smul_comp (a:=s) (b:=t)
    (fun x _ => Real.hasDerivAt_exp x) continuous_exp.continuousOn ch
  rw [intervalIntegral.integral_of_le (exp_le_exp.mpr e)] at b
  have j : (fun y => ∫ x in Ioc (0:ℝ) n, density s f (x,y)) = H := by
    funext y
    rw [show H y = _ from intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  rw [j,←b]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le e] at hy
  have g (x : ℝ) : density s f (x,exp y) = (exp y)⁻¹ • line38 f (exp_pos y) x := by
    simp [density,up,line38,point38,max_eq_right (exp_le_exp.mpr hy.1)]
  simp only [Function.comp_apply,H,g,intervalIntegral.integral_smul,horo43]
  rw [smul_inv_smul₀ (exp_pos _).ne']
end MX91
