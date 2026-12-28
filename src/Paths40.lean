import End39
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

def pt40 (x y : ℝ) : ℂ := ⟨x,y⟩

theorem xy40 (x y : ℝ) : pt40 x y = x + (y:ℂ)*Complex.I := by
  apply Complex.ext <;> simp [pt40]

theorem shift40 {R : ℂ → ℝ} {c : ℝ} {z r : ℂ} {p : ℝ → ℂ}
    (d : HasLineDerivAt ℝ R c z r) (m : ∀ s : ℝ, z + (s-x) • r = p s) :
    HasDerivAt (fun s => R (p s)) c x := by
  let L := fun t : ℝ => R (z + t • r)
  have j : HasDerivAt L c (x-x) := by rw [sub_self];exact d
  have e := j.comp (h:=fun s => s-x) x ((hasDerivAt_id' x).sub_const x)
  simpa only [Function.comp_def,L,m,mul_one] using e

theorem alongX40 {R : ℂ → ℝ} {c : ℝ}
    (d : HasLineDerivAt ℝ R c (pt40 x y) 1) :
    HasDerivAt (fun s => R (pt40 s y)) c x := by
  apply shift40 d
  intro s
  apply Complex.ext <;> simp [pt40]

theorem alongY40 {R : ℂ → ℝ} {c : ℝ}
    (d : HasLineDerivAt ℝ R c (pt40 x y) Complex.I) :
    HasDerivAt (fun s => R (pt40 x s)) c y := by
  apply shift40 d
  intro s
  apply Complex.ext <;> simp [pt40]

def pair40 (r s : ℂ → ℝ) (z : ℂ) := (r z : ℂ) + (s z : ℂ)*Complex.I

theorem pairD40 {r s : ℂ → ℝ} {p : ℝ → ℂ}
    (dr : HasDerivAt (fun t => r (p t)) a x)
    (ds : HasDerivAt (fun t => s (p t)) b x) :
    HasDerivAt (fun t => pair40 r s (p t)) ((a:ℂ)+(b:ℂ)*Complex.I) x :=
  dr.ofReal_comp.add (ds.ofReal_comp.mul_const Complex.I)

theorem pairC40 {r s : ℂ → ℝ} {z : ℂ}
    (u : ContinuousAt r z) (v : ContinuousAt s z) :
    ContinuousAt (pair40 r s) z :=
  (Complex.continuous_ofReal.continuousAt.comp u).add
    ((Complex.continuous_ofReal.continuousAt.comp v).mul continuousAt_const)

def plane40 (f : ℍ → ℂ) := pair40 (coord37 f Complex.re) (coord37 f Complex.im)
def pd40 (r : ℂ) (f : ℍ → ℂ) := pair40
  (partial37 r (coord37 f Complex.re)) (partial37 r (coord37 f Complex.im))
def pdd40 (r : ℂ) (f : ℍ → ℂ) := pair40
  (partial37 r (partial37 r (coord37 f Complex.re)))
  (partial37 r (partial37 r (coord37 f Complex.im)))

theorem val40 (F : Field31) (x : ℝ) (hy : 0 < y) :
    plane40 (pull33 F) (pt40 x y) = F x y := by
  rw [plane40,pair40,coord37,coord37,dif_pos (show 0 < (pt40 x y).im from hy),dif_pos
    (show 0 < (pt40 x y).im from hy),Complex.re_add_im]
  rfl

theorem Eigen37.planeEq40 (e : Eigen37 l f) (x : ℝ) (hy : 0 < y) :
    pdd40 Complex.I f (pt40 x y) =
      (-(l:ℂ)/(y:ℂ)^2) * plane40 f (pt40 x y) - pdd40 1 f (pt40 x y) := by
  have r := (e.1 (pt40 x y) hy).2
  have s := (e.2 (pt40 x y) hy).2
  unfold laplace37 at r s
  have z : (pt40 x y).im = y := rfl
  rw [z] at r s
  have nr := congrArg Complex.ofReal r
  have ns := congrArg Complex.ofReal s
  push_cast at nr ns
  unfold plane40 pdd40 pair40
  have nz := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp
  linear_combination -nr - Complex.I*ns

end Spec
end Estimate
end MX19
