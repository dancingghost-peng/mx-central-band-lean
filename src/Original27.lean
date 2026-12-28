import Cosh27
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
theorem absolute_logM {T : ℝ} {s : ℂ} (hi' : IntegrableOn (physical T s) (Set.Ioi 0)) :
    Integrable (logM T s) := by
  let g := fun x : ℝ => Real.exp (x/2)
  have hd : ∀ x, HasDerivAt g (g x/2) x := by
    intro x
    simpa [g,div_eq_mul_inv] using ((hasDerivAt_id' x).div_const 2).exp
  have hi : InjOn g Set.univ := by
    intro x _ y _ e
    linarith [Real.exp_injective e]
  have he : g '' Set.univ = Set.Ioi (0:ℝ) := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩;exact Real.exp_pos _
    · intro h
      exact ⟨2*Real.log y,mem_univ _,by simp [g,Real.exp_log (show 0 < y from h)]⟩
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hi (physical T s)
  rw [he,integrableOn_univ] at h
  apply ((h.mp hi').const_mul (2:ℂ)).congr
  filter_upwards with x
  have hn : (g x:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [abs_of_pos (by unfold g;positivity : 0 < g x/2),Complex.real_smul,physical,
    show Real.log (g x) = x/2 from Real.log_exp _,logM,logKernel,Complex.ofReal_div,
    Complex.ofReal_div,Complex.ofReal_ofNat,← mul_div_assoc s (x:ℂ)]
  change 2 * ((↑(g x)/2)*(kernelT T (g x)*_ / ↑(g x))) = kernelT T (g x)*_
  field_simp


structure BK6 (T : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (logKernel T)
  small : BesselMove T
  holo : DifferentiableOn ℂ (mell T) {s | s.re ∈ Set.Ioo (-10) 102}
  absolute : IntegrableOn (densityM (kernelT T) (1/4)) (Set.Ioi 0)
  positive : ∀ s : ℂ, s.re ∈ Set.Ioo 0 (1/4) → mell T s = momentM (kernelT T) s

def BK6Input := ∀ T : ℝ, 1 ≤ T → FirstKind T → BK6 T
theorem BK6Input.feed (b : BK6Input) : Positive65 := by
  intro T ht ht'
  have u := b T ht ht'
  exact ⟨u.smooth,u.small,u.holo,absolute_logM u.absolute,u.positive⟩

set_option maxRecDepth 14000 in
theorem original_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : GammaStrip G) (origin : BK6Input) (sp : BK313) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach st.build (from_positive st.build origin.feed)).lib sgn cutoff)
    (_grade : Graded (a.attach st.build (from_positive st.build origin.feed)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact final_eight heps mother g K (enlarged G) W D₀ hk hw hD q₀ st.build origin.feed
    (sp.feed (by positivity : 0 < ε/3))

end Spec

end Estimate
end MX19
