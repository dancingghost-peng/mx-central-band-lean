import Bounded93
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

open MX92
variable {f g : ℍ → ℂ}
def flatC (f : ℍ → ℂ) (x : ℂ) : ℂ :=
  ⟨coord37 f Complex.re x,coord37 f Complex.im x⟩
def Jet (f : ℍ → ℂ) := ∀ x, H37 x → ContDiffAt ℝ ∞ (flatC f) x

theorem jet_mk (p : Sm (coord37 f Complex.re)) (q : Sm (coord37 f Complex.im)) : Jet f :=
  fun x e => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x ((p x e).prodMk (q x e))
theorem jet_probe (p : Probe n) : Jet p.f :=
  jet_mk (fun x h => (p.smooth x h).1) (fun x h => (p.smooth x h).2)

theorem Jet.rr (v : Jet f) : Sm (coord37 f Complex.re) :=
  fun x h => Complex.reCLM.contDiff.contDiffAt.comp x (v _ h)
theorem Jet.ii (v : Jet f) : Sm (coord37 f Complex.im) :=
  fun x h => Complex.imCLM.contDiff.contDiffAt.comp x (v _ h)
theorem Jet.df (q : Jet f) (z : ℍ) : DifferentiableAt ℝ (flatC f) (z:ℂ) :=
  (q _ z.im_pos).differentiableAt (by simp)

theorem flat_val (z : ℍ) : flatC f z = f z := by
  simp [flatC,coord37,z.im_pos]
theorem flat_add : flatC (f+g) = flatC f + flatC g := by
  funext z; apply Complex.ext <;> by_cases h : 0<z.im <;> simp [flatC,coord37,h]
theorem flat_mul (c : ℂ) : flatC (c • f) = c • flatC f := by
  funext z; apply Complex.ext <;> by_cases h : 0<z.im <;> simp [flatC,coord37,h]
theorem jet_zero : Jet 0 := by
  rw [Jet,show flatC 0 = (fun _ => 0) by funext z;apply Complex.ext <;> simp [flatC,coord37]]
  exact fun _ _ => contDiffAt_const
theorem Jet.add (q : Jet f) (r : Jet g) : Jet (f+g) := by
  rw [Jet,flat_add]
  exact fun x h => (q x h).add (r x h)
theorem Jet.mul (q : Jet f) (c : ℂ) : Jet (c • f) := by
  rw [Jet,flat_mul]
  exact fun x h => contDiffAt_const.smul (q x h)

theorem grd (q : Jet f) (v : ℂ) (z : ℍ) :
    grad v f z = (z.im:ℂ) * fderiv ℝ (flatC f) z v := by
  unfold grad
  congr 1
  apply Complex.ext
  · exact congrArg (fun d : ℂ →L[ℝ] ℝ => d v)
      ((Complex.reCLM.hasFDerivAt.comp (z:ℂ) (q.df z).hasFDerivAt).fderiv)
  exact congrArg (fun d : ℂ →L[ℝ] ℝ => d v)
      ((Complex.imCLM.hasFDerivAt.comp (z:ℂ) (q.df z).hasFDerivAt).fderiv)

theorem grd0 (v : ℂ) : grad v 0 = 0 := by
  funext z
  rw [grd jet_zero,show flatC 0 = (fun _ => 0) by funext x;apply Complex.ext <;> simp [flatC,coord37]]
  simp
theorem Jet.ga (q : Jet f) (r : Jet g) (v : ℂ) :
    grad v (f+g) = grad v f + grad v g := by
  funext z
  rw [Pi.add_apply,grd (q.add r),grd q,grd r,flat_add,fderiv_add (q.df z) (r.df z)]
  simp [mul_add]
theorem Jet.gm (q : Jet f) (c v : ℂ) :
    grad v (c • f) = c • grad v f := by
  funext z
  rw [Pi.smul_apply,grd (q.mul c),grd q,flat_mul,fderiv_const_smul (q.df z)]
  simp only [smul_apply,smul_eq_mul];ring
theorem Jet.gc (q : Jet f) (v : ℂ) : Continuous (grad v f) :=
  (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((q.rr.pd v).cont.prodMk (q.ii.pd v).cont))
end MX93
