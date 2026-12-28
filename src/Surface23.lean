import Level23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

/-- Column d fixes both original Poisson frequencies. x is log c.
The compact test acts on the unscaled q₁ variable. -/
structure Source23 where
  p : ℕ → ℝ → Test
  sm : ∀ d y, ContDiff ℝ ∞ (fun x : ℝ => (p d x).f y)
  bump : 𝓢(Plane,ℂ)
  cp : HasCompactSupport (⇑bump)

namespace Source23
variable (a : Source23)
def oscill (r : ℤ) (v : ℕ) (y : ℝ) (z : Plane) :=
  (𝐞 (-(y*(Real.exp (z 1)/Real.exp (z 0)))):ℂ) *
  (𝐞 (-Real.exp (z 1)/(r*v)):ℂ)

theorem sm_oscill (r : ℤ) (v : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (oscill r v y) := by
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have h₀ : ContDiff ℝ ∞ (fun z : Plane => z 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).contDiff
  have h₁ : ContDiff ℝ ∞ (fun z : Plane => z 1) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).contDiff
  unfold oscill
  simp only [fourierChar_apply,div_eq_mul_inv,← Real.exp_neg]
  fun_prop

def fibre (r : ℤ) (v : ℕ) (y : ℝ) (d : ℕ) (z : Plane) :=
  a.bump z * ((a.p d (z 0)).f y * oscill r v y z)

def sheets (r : ℤ) (v : ℕ) (y : ℝ) : Sheet := fun d =>
  (show HasCompactSupport (a.fibre r v y d) from
    a.cp.mul_right (f':=fun z => (a.p d (z 0)).f y * oscill r v y z)).toSchwartzMap
      ((a.bump.smooth ⊤).mul (((a.sm d y).comp
        (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).contDiff).mul (sm_oscill r v y)))

variable {c l : ℕ}
theorem fibre_integral (r : ℤ) (v d : ℕ) (hc : 0 < c) (hl : 0 < l)
    (hb : a.bump (pt (Real.log c) (Real.log l)) = 1) :
    Integrable (fun y : ℝ => a.sheets r v y d (pt (Real.log c) (Real.log l))) ∧
    (∫ y : ℝ, a.sheets r v y d (pt (Real.log c) (Real.log l))) =
      post23 (a.p d (Real.log c)) c l r v := by
  let p := a.p d (Real.log c)
  let z := pt (Real.log c) (Real.log l)
  let char := (𝐞 (-(l:ℝ)/(r*v)):ℂ)
  let f := fun y : ℝ => (𝐞 (-(y*((l:ℝ)/c))):ℂ) * p.f y
  have h : Integrable f := by
    refine p.int.mono ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hp := p.sm.continuous
      simp only [f,fourierChar_apply]
      fun_prop
    · filter_upwards with x
      simp only [f,norm_mul,Circle.norm_coe,one_mul,le_refl]
  have he : (fun y : ℝ => a.sheets r v y d z) = fun y => f y * char := by
    funext y
    change a.fibre r v y d z = _
    have h₁ : z 1 = Real.log l := rfl
    have h₀ : z 0 = Real.log c := rfl
    unfold fibre oscill
    change a.bump z = 1 at hb
    rw [hb,one_mul,h₁,h₀,Real.exp_log (by positivity),Real.exp_log (by positivity)]
    unfold f char p
    ring
  rw [he,integral_mul_const]
  refine ⟨h.mul_const char,?_⟩
  simp only [post23,Real.fourier_real_eq,Circle.smul_def,smul_eq_mul,f,p,char]
end Source23
end MX19
