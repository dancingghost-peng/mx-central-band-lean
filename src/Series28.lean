import OneJ28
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

theorem joint_raw {T : ℝ} (ht : 1 ≤ T) (u : ℝ) {s : ℂ} (a : 0 < s.re) (b : s.re < 1/3) :
    (∫ y in Set.Ioi (0:ℝ), joint T s y u) = (rawM T s u+rawM T s (-u))/2 := by
  rw [← one_mell ht u a b,← one_mell ht (-u) a b,momentM,momentM,
    ← integral_add (one_abs ht u a b) (one_abs ht (-u) a b),← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [joint,bpair,densityM,densityM];ring

theorem series_positive {T : ℝ} (ht : 1 ≤ T) {s : ℂ} (a : 0 < s.re) (b : s.re < 1/3) :
    mell T s = momentM (kernelT T) s := by
  have hx : momentM (kernelT T) s = ∫ u, ∫ y in Set.Ioi (0:ℝ), joint T s y u := by
    rw [← integral_integral_swap (joint_cost ht a b)]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      (joint_first hy T s).symm)
  obtain ⟨hi,eq⟩ := shiftM ht a
  rw [hx,← eq]
  simp_rw [fun u => joint_raw ht u a b]
  rw [integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self (rawM T s) volume]
  ring

theorem series_kernel {T : ℝ} (ht : 1 ≤ T) : BK6 T := by
  refine ⟨kernel_smooth ht,moved_four ht,mell_holo ht,positive_abs ht (by norm_num) (by norm_num),?_⟩
  exact fun _ h => series_positive ht h.1 (by linarith [h.2])

theorem series_bk6 : BK6Input := fun _ ht _ => series_kernel ht

set_option maxRecDepth 14000 in
theorem series_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : GammaStrip G) (sp : BK313) :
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
    (_raw : Corrected (a.attach st.build (from_positive st.build series_bk6.feed)).lib sgn cutoff)
    (_grade : Graded (a.attach st.build (from_positive st.build series_bk6.feed)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact original_eight heps mother g K G W D₀ hk hw hD q₀ st series_bk6 sp


end Spec

end Estimate
end MX19
