import Ball36
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

def radial36 (t : ℝ) (f : ℍ → ℂ) (z : ℍ) := ∫ w in Metric.ball z t, f w

theorem kernelRow36 (t : ℝ) (f j : ℍ → ℂ) (z : ℍ) :
    (∫ w : ℍ, kernel36 t f j (z,w)) = f z * star (radial36 t j z) := by
  have e : (fun w => kernel36 t f j (z,w)) =
      (Metric.ball z t).indicator (fun w => f z * star (j w)) := by
    funext w
    simp only [kernel36,Set.indicator,Metric.mem_ball]
  rw [e,integral_indicator measurableSet_ball,integral_const_mul,radial36]
  exact congrArg (fun x : ℂ => f z * x) (integral_conj (f:=j) (μ:=volume.restrict (Metric.ball z t)))

theorem kernelCol36 (t : ℝ) (f j : ℍ → ℂ) (w : ℍ) :
    (∫ z : ℍ, kernel36 t f j (z,w)) = radial36 t f w * star (j w) := by
  have e : (fun z => kernel36 t f j (z,w)) =
      (Metric.ball w t).indicator (fun z => f z * star (j w)) := by
    funext z
    simp only [kernel36,Set.indicator,Metric.mem_ball,dist_comm w z]
  rw [e,integral_indicator measurableSet_ball,integral_mul_const,radial36]

theorem radialPair36 (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n)
    (v : F ∈ atLevel33 R n false k) (w : G ∈ atLevel33 R n false k) (t : ℝ) :
    (∫ z in region33 n, pull33 F z * star (radial36 t (pull33 G) z)) =
     ∫ z in region33 n, radial36 t (pull33 F) z * star (pull33 G z) := by
  let u := kernel36 t (pull33 F) (pull33 G)
  have st (b : eff33 n) (z : ℍ × ℍ) : u (b • z) = u z := by
    change (if dist (b • z.2) (b • z.1) < t then pull33 F (b • z.1) * star (pull33 G (b • z.2)) else 0) = _
    rw [dd36,(stable36 v.2).eff,(stable36 w.2).eff];rfl
  have L := fdLeft36 sf
  have D := fdRight36 sf
  have b := kernelInt36 sf t (c.cont _ v.1) (c.cont _ w.1) (a.lp sf v.1 v.2)
    (a.lp sf w.1 w.2) (stable36 w.2)
  have d := (L.integrableOn_iff D st).mp b
  have e := L.setIntegral_eq D st
  rw [setIntegral_prod u b] at e
  rw [IntegrableOn,planeSq36,← Measure.prod_restrict,Measure.restrict_univ] at d
  rw [planeSq36,← Measure.prod_restrict,Measure.restrict_univ,integral_prod_symm u d] at e
  simp only [u,kernelRow36,kernelCol36] at e
  exact e

theorem radialOrth36 (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n)
    (v : F ∈ atLevel33 R n false k) (w : G ∈ atLevel33 R n false k)
    {t x y : ℝ} (e : ∀ z, radial36 t (pull33 F) z = x * pull33 F z)
    (d : ∀ z, radial36 t (pull33 G) z = y * pull33 G z) (ne : x ≠ y) :
    pet32 (μ33 n) F G = 0 := by
  have b := radialPair36 a c sf v w t
  have h (z : ℍ) : pull33 F z * star (radial36 t (pull33 G) z) =
      (y:ℂ) * dot33 F G z := by rw [d,star_mul,show star (y:ℂ) = (y:ℂ) by simp,dot33];ring
  simp_rw [h,e,mul_assoc] at b
  rw [integral_const_mul,integral_const_mul] at b
  rw [μ33,Ω33,pet33]
  exact (mul_eq_zero.mp ((sub_mul (x:ℂ) y (∫ z in region33 n, dot33 F G z)).trans
    (sub_eq_zero.mpr b.symm))).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))

end Spec

end Estimate
end MX19
