import Physical25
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


open scoped SchwartzMap
abbrev Axes := Fin 11 → ℝ
abbrev Coords := Axes × Plane

structure Mother where
  size : ℝ
  bump : 𝓢(Plane,ℂ)
  cp : HasCompactSupport (⇑bump)
  n : Test
  q : Test
  q' : Test
  inv : ℝ → ℝ
  reg : ContDiff ℝ ∞ inv
  g : 𝓢(ℝ,ℂ)
  h : 𝓢(ℝ,ℂ)

namespace Mother
variable (m : Mother)
def x₂ (x : Coords) := x.1 0 + x.1 1 * Real.exp (x.2 0)
def nx (x : Coords) := x.1 2 * Real.exp (x.2 0) + x.1 3
def amplitude (x : Coords) :=
  m.n.f (nx x) * m.q.f (x.1 0) * m.q'.f (x₂ x) * (x.1 4:ℂ)
def u (x : Coords) := x.1 5 * m.inv (x.1 0)
def v (x : Coords) := x.1 6 * m.inv (x₂ x)
def first (x : Coords) :=
  (x.1 7 * m.inv (x.1 0) - x.1 8 * m.inv (x₂ x))*Real.exp (-(x.2 0))
def second (x : Coords) :=
  -(x.1 9 * Real.exp (x.2 1 - x.2 0)) - x.1 10 * Real.exp (x.2 1)

theorem smooth_axis (i : Fin 2) : ContDiff ℝ ∞ (fun z : Coords => z.2 i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) i).contDiff.comp contDiff_snd

theorem smooth_coeff (i : Fin 11) : ContDiff ℝ ∞ (fun z : Coords => z.1 i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst

def profile : Profile Axes where
  pars := Metric.closedBall 0 m.size
  box := tsupport (⇑m.bump)
  ck := isCompact_closedBall _ _
  cb := m.cp
  A x := m.bump x.2 * m.amplitude x
  p x := m.first x + second x
  u := m.u
  v := m.v
  g := m.g
  h := m.h
  a := by
    have hb := m.bump.smooth ⊤
    have hn := m.n.sm
    have hq := m.q.sm
    have hh := m.q'.sm
    have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have h₀ := smooth_axis 0
    have hp := smooth_coeff
    unfold amplitude nx x₂
    fun_prop
  phase := by
    have hi := m.reg
    have h₀ := smooth_axis 0
    have h₁ := smooth_axis 1
    have hp := smooth_coeff
    unfold first second x₂
    fun_prop
  one := (smooth_coeff 5).mul (m.reg.comp (smooth_coeff 0))
  two := (smooth_coeff 6).mul (m.reg.comp
    ((smooth_coeff 0).add ((smooth_coeff 1).mul (smooth_axis 0).exp)))
end Mother

end Estimate
end MX19
