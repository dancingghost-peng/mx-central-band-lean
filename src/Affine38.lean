import Action33
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

def point38 (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨⟨x,y⟩,hy⟩

def line38 (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) := f (point38 x hy)

theorem lineCont38 (v : Continuous f) {y : ℝ} (hy : 0 < y) : Continuous (line38 f hy) := by
  apply v.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
  rw [show (fun x : ℝ => (⟨x,y⟩:ℂ)) = (fun x : ℝ => (x:ℂ)+y*Complex.I) by
    funext x
    apply Complex.ext <;> simp]
  fun_prop

def affine38 {a : ℝ} (ha : 0 < a) (b : ℝ) (z : ℍ) : ℍ :=
  ⟨a*(z:ℂ)+b,by simpa using mul_pos ha z.im_pos⟩

theorem affineIm38 {a : ℝ} (ha : 0 < a) (b : ℝ) (z : ℍ) :
    (affine38 ha b z).im = a*z.im := by
  simp [affine38]

theorem affinePoint38 {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (b x : ℝ) :
    affine38 ha b (point38 x hy) = point38 (a*x+b) (mul_pos ha hy) := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [point38,affine38]

theorem affineCont38 {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (affine38 ha b) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : ℍ => (a:ℂ)*(z:ℂ)+b)
  fun_prop

def primitiveBound38 (v : ℝ → ℂ) :=
  ∃ C : ℝ, ∀ a b : ℝ, ‖∫ x in a..b, v x‖ ≤ C

theorem primitiveBound38.affine {v : ℝ → ℂ} (u : primitiveBound38 v)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) : primitiveBound38 (fun x => v (a*x+b)) := by
  obtain ⟨C,W⟩ := u
  refine ⟨‖a⁻¹‖*C, fun r s => ?_⟩
  rw [intervalIntegral.integral_comp_mul_add v ha,norm_smul]
  exact mul_le_mul_of_nonneg_left (W _ _) (norm_nonneg _)

theorem primitiveBound38.add {v w : ℝ → ℂ} (u : primitiveBound38 v)
    (p : primitiveBound38 w) (hv : Continuous v) (hw : Continuous w) :
    primitiveBound38 (fun x => v x+w x) := by
  obtain ⟨C,V⟩ := u
  obtain ⟨D,W⟩ := p
  refine ⟨C+D,fun a b => ?_⟩
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  exact (norm_add_le _ _).trans (add_le_add (V _ _) (W _ _))

theorem primitiveBound38.mul {v : ℝ → ℂ} (u : primitiveBound38 v) (c : ℂ) :
    primitiveBound38 (fun x => c*v x) := by
  obtain ⟨C,V⟩ := u
  refine ⟨‖c‖*C,fun a b => ?_⟩
  rw [intervalIntegral.integral_const_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (V _ _) (norm_nonneg _)

end Spec
end Estimate
end MX19
