import Scale49
import Sheets49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

abbrev V := Fin 11 → ℝ
abbrev Dom := V × Plane
def x (z : Dom) := exp (z.2 0)
def y (z : Dom) := exp (z.2 1)
def q₂ (z : Dom) := z.1 0+z.1 1*x z
def nv (z : Dom) := z.1 2*x z+z.1 3*z.1 0
def first (z : Dom) := z.1 4*ρ (z.1 0)
def last (z : Dom) := z.1 5*ρ (q₂ z)
def LHS (z : Dom) := (1-z.1 10)*first z+z.1 10*last z
def RHS (z : Dom) := (1-z.1 10)*last z+z.1 10*first z
def phase (z : Dom) := (1-2*z.1 10)*(z.1 6/x z*ρ (z.1 0)-z.1 7/x z*ρ (q₂ z)) -
  z.1 8*y z/x z-z.1 9*y z
def A (z : Dom) : ℂ := ((pad z.2*one.bump (nv z)*(densityQ (z.1 0)*densityQ (q₂ z)):ℝ):ℂ)
theorem coords (i : Fin 11) : ContDiff ℝ ∞ (fun z : Dom => z.1 i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst
theorem xp : ContDiff ℝ ∞ x :=
  contDiff_exp.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).contDiff.comp contDiff_snd)
theorem yp : ContDiff ℝ ∞ y :=
  contDiff_exp.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).contDiff.comp contDiff_snd)
theorem qp : ContDiff ℝ ∞ q₂ := (coords 0).add ((coords 1).mul xp)
theorem fp : ContDiff ℝ ∞ first := (coords 4).mul (ρ_smooth.comp (coords 0))
theorem lp : ContDiff ℝ ∞ last := (coords 5).mul (ρ_smooth.comp qp)
theorem ap : ContDiff ℝ ∞ A := by
  have hd : ContDiff ℝ ∞ densityQ := one.bump.contDiff.mul ρ_smooth
  have hn : ContDiff ℝ ∞ nv := ((coords 2).mul xp).add ((coords 3).mul (coords 0))
  exact Complex.ofRealCLM.contDiff.comp (((pad.contDiff.comp contDiff_snd).mul
    (one.bump.contDiff.comp hn)).mul ((hd.comp (coords 0)).mul (hd.comp qp)))
def fixed : Profile V where
  pars := Metric.closedBall 0 16
  box := Metric.closedBall 0 12
  ck := isCompact_closedBall _ _
  cb := isCompact_closedBall _ _
  A := A
  p := phase
  u := LHS
  v := RHS
  a := ap
  phase := by
    have h (z : Dom) : x z ≠ 0 := (exp_pos _).ne'
    exact ((((contDiff_const.sub (contDiff_const.mul (coords 10))).mul
      ((((coords 6).div xp h).mul (ρ_smooth.comp (coords 0))).sub
       (((coords 7).div xp h).mul (ρ_smooth.comp qp)))).sub
        (((coords 8).mul yp).div xp h)).sub ((coords 9).mul yp))
  one := ((contDiff_const.sub (coords 10)).mul fp).add ((coords 10).mul lp)
  two := ((contDiff_const.sub (coords 10)).mul lp).add ((coords 10).mul fp)
  g := g
  h := gc
end MX49
