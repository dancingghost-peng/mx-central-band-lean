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

open Matrix
def center : ℍ := point38 0 (by norm_num : (0:ℝ)<1)
def affine (z w : ℍ) := point38 (z.re+z.im*w.re) (mul_pos z.im_pos w.im_pos)
theorem affine_center (z : ℍ) : affine z center = z := by
  ext; simp [center,affine,point38]
  rfl
theorem affine_iso (z : ℍ) : Isometry (affine z) := by
  have e : affine z = (fun v : ℍ => z.re +ᵥ v) ∘
      (fun v : ℍ => (⟨z.im,z.im_pos⟩ : {x : ℝ // 0<x}) • v) := by
    funext w
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [affine,point38,UpperHalfPlane.coe_vadd,
      UpperHalfPlane.coe_pos_real_smul]
  rw [e]
  exact (UpperHalfPlane.isometry_real_vadd _).comp (UpperHalfPlane.isometry_pos_mul _)

def mat (z : ℍ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![z.im,z.re;0,1] (by simp [det_fin_two,z.im_ne_zero])
theorem frame (z : ℍ) : affine z = fun w => mat z • w := by
  have h : 0 < (mat z).det.val := by
    change 0 < det !![z.im,z.re;0,1]
    simpa [det_fin_two] using z.im_pos
  funext w
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos h]
  apply Complex.ext <;> simp [affine,point38,mat,UpperHalfPlane.num,UpperHalfPlane.denom,add_comm]

theorem frame_int (z : ℍ) (f : ℍ → ℂ) : (∫ w, f (affine z w)) = ∫ w, f w := by
  rw [frame]
  exact (measurePreserving_smul (mat z) (volume : Measure ℍ)).integral_comp
    (measurableEmbedding_const_smul (mat z)) f

def sigma := (1+Real.sqrt 5)/2
def profile (d : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, (t*(1-t))^(sigma-1) / ((cosh d-1)/2+t)^sigma) / (4*π)
def kernel (z w : ℍ) : ℝ := profile (dist z w)
theorem sigma_spec : 1 < sigma ∧ sigma*(sigma-1)=1 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  unfold sigma
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem profile_nonneg (d : ℝ) : 0 ≤ profile d := by
  unfold profile
  apply div_nonneg _ (by positivity)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have h := ht.1
  have a := sub_nonneg.mpr ht.2
  have b := sub_nonneg.mpr (Real.one_le_cosh d)
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg h a) _) (Real.rpow_nonneg (by positivity) _)

theorem profile_meas : Measurable profile := by
  unfold profile
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply Measurable.div_const
  have m : Measurable (Function.uncurry (fun d t : ℝ =>
      (t*(1-t))^(sigma-1) / ((cosh d-1)/2+t)^sigma)) := by
    unfold Function.uncurry
    fun_prop
  exact m.stronglyMeasurable.integral_prod_right.measurable

theorem km (z : ℍ) : Measurable (kernel z) :=
  profile_meas.comp (measurable_const.dist measurable_id)

def conv (K : ℝ → ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∫ w, (K (dist z w) : ℂ)*f w

theorem change_frame (K : ℝ → ℝ) (f : ℍ → ℂ) (z : ℍ) (b : G33) :
    conv K f (b • z) = ∫ w, (K (dist center w) : ℂ)*f (b • affine z w) := by
  unfold conv
  rw [←(mp33 b).integral_comp (emb33 b),
    ← frame_int z]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  have a : dist (b • z) (b • affine z w) = dist center w :=
    ((gIso36 b).dist_eq z (affine z w)).trans (by
      simpa only [affine_center] using (affine_iso z).dist_eq center w)
  simp only [a]

theorem autom (K : ℝ → ℝ) (f : ℍ → ℂ) (a : Autom33 n false 0 f) :
    Autom33 n false 0 (conv K f) := by
  intro b hb z
  rw [change_frame K f z b]
  have u := change_frame K f z 1
  simp only [one_smul] at u
  simp_rw [stable36 a b hb]
  simp [u,phase33]
end MX91
