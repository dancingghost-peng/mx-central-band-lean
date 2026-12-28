import Cross23
import Surface23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

open MX

/-- Smooth samples on the q- and n-axes. The reciprocal is only used
on the q-window. It can be cut off smoothly away from zero. -/
structure Profiles23 where
  Q : Test
  N : Test
  p : Test
  inv : ℝ → ℝ
  smooth : ContDiff ℝ ∞ inv
  X : ℕ
  r : ℤ
  u : ℕ
  v : ℕ

namespace Profiles23
variable (a : Profiles23)
def amp (i : ℤ) (y : ℝ) :=
  a.Q.f y * ((a.inv y:ℂ) * 𝓕 a.p.f (i*a.inv y))
theorem amp_sm (i : ℤ) : ContDiff ℝ ∞ (a.amp i) := by
  have hf : ContDiff ℝ ∞ (𝓕 a.p.f) := (𝓕 a.p.sch).smooth ⊤
  have hq := a.Q.sm
  have hx := a.smooth
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold amp
  fun_prop

def left (x : ℝ) := Real.exp x/a.v
def right (x : ℝ) := Real.exp x/a.u
def step (x : ℝ) := (a.left x - a.right x)/a.r
def phase (i i' : ℤ) (x y : ℝ) :=
  (i:ℝ)*a.X*a.inv y/a.left x - (i':ℝ)*a.X*a.inv (y+a.step x)/a.right x
def main (i i' : ℤ) (x y : ℝ) :=
  a.N.f (a.left x+a.r*y) * (a.amp i y * star (a.amp i' (y+a.step x))) *
    (𝐞 (a.phase i i' x y):ℂ)

theorem main_sm (i i' : ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun w => a.main i i' (x w) (y w)) := by
  have h₁ := a.amp_sm i
  have h₂ := a.amp_sm i'
  have hn := a.N.sm
  have hs := a.smooth
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hconj : ContDiff ℝ ∞ (fun z : ℂ => star z) := Complex.conjCLE.contDiff
  have hl : ContDiff ℝ ∞ (fun w => a.left (x w)) := hx.exp.div_const _
  have hr : ContDiff ℝ ∞ (fun w => a.right (x w)) := hx.exp.div_const _
  have hd : ContDiff ℝ ∞ (fun w => a.step (x w)) := (hl.sub hr).div_const _
  have hp : ContDiff ℝ ∞ (fun w => a.phase i i' (x w) (y w)) := by
    unfold phase left right
    simp only [div_eq_mul_inv,mul_inv_rev,← Real.exp_neg]
    fun_prop
  refine (hn.comp (hl.add (contDiff_const.mul hy))).mul
    ((h₁.comp hy).mul (hconj.comp (h₂.comp (hy.add hd)))) |>.mul ?_
  simp only [fourierChar_apply]
  fun_prop

def test (i i' : ℤ) (x : ℝ) : Test where
  f := a.main i i' x
  sm := a.main_sm i i' contDiff_const contDiff_id
  cp := by
    obtain ⟨s,hc,hs⟩ := exists_compact_iff_hasCompactSupport.mpr a.Q.cp
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨s,hc,fun y hy => ?_⟩
    simp [main,amp,hs y hy]

def src (h h' : ℕ → ℤ) (b : 𝓢(Plane,ℂ)) (hc : HasCompactSupport (⇑b)) : Source23 where
  p d := a.test (h d) (h' d)
  sm d y := a.main_sm (h d) (h' d) contDiff_id (contDiff_const (c:=y))
  bump := b
  cp := hc
end Profiles23
end MX19
