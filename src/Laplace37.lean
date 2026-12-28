import Transfer37
import Mathlib.Analysis.Calculus.ContDiff.Comp
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


open scoped Classical
def partial37 (v : ℂ) (f : ℂ → ℝ) (x : ℂ) := fderiv ℝ f x v
def laplace37 (f : ℂ → ℝ) (x : ℂ) :=
  -(x.im^2) * (partial37 1 (partial37 1 f) x +
    partial37 Complex.I (partial37 Complex.I f) x)
def PDE37 (l : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ w, H37 w → ContDiffAt ℝ 2 f w ∧ laplace37 f w = l * f w
def coord37 (f : ℍ → ℂ) (p : ℂ → ℝ) (w : ℂ) :=
  if h : 0 < w.im then p (f ⟨w,h⟩) else 0
def Eigen37 (l : ℝ) (f : ℍ → ℂ) : Prop :=
  PDE37 l (coord37 f Complex.re) ∧ PDE37 l (coord37 f Complex.im)

theorem coord37val (f : ℍ → ℂ) (p : ℂ → ℝ) (z : ℍ) :
    onH37 (coord37 f p) z = p (f z) := by
  rw [onH37,coord37,dif_pos (show 0 < (z:ℂ).im from z.im_pos)]

variable {l : ℝ} {f : ℂ → ℝ}
theorem PDE37.jet (a : PDE37 l f) (v : ℂ) : Jet37 f (partial37 v f)
    (partial37 v (partial37 v f)) v := by
  have d (x : ℂ) (hx : H37 x) : ContDiffAt ℝ 1 (partial37 v f) x :=
    ((a x hx).1.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  refine ⟨fun x hx => (a x hx).1.continuousAt, fun x hx => (d x hx).continuousAt,?_,?_,?_⟩
  · intro x hx
    exact ((d x hx).fderiv_right (m:=0) (by norm_num) |>.clm_apply
      (contDiffAt_const (c:=v))).continuousAt
  · intro x hx
    exact ((a x hx).1.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v
  intro x hx
  exact (d x hx).differentiableAt_one.hasFDerivAt.hasLineDerivAt v

theorem PDE37.classical (a : PDE37 l f) : Classical37 l f :=
  ⟨_,_,_,_,a.jet 1,a.jet Complex.I,fun x hx => (a x hx).2⟩

end Spec
end Estimate
end MX19
