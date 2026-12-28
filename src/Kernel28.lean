import Fubini28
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
theorem physical_analytic {T : ℝ} (ht : 1 ≤ T) : AnalyticOnNhd ℂ (lM T) (bandM 0 (1/4)) := by
  intro z hz
  have h0 : 0 < z.re := hz.1
  have h1 : z.re < 1/4 := hz.2
  have a := absolute_logM (positive_abs ht
    (s:=↑(z.re/2:ℝ)) (by simp;linarith) (by simp;linarith))
  have b := absolute_logM (positive_abs ht
    (s:=↑(1/4:ℝ)) (by norm_num) (by norm_num))
  exact analytic_log (a:=z.re/2) (b:=1/4) (kernel_smooth ht).continuous a b z
    ⟨half_lt_self h0,h1⟩

theorem bk_positive {T : ℝ} (ht : 1 ≤ T) (sp : BK313) (s : ℂ)
    (hs : s.re ∈ Set.Ioo 0 (1/4)) : mell T s = momentM (kernelT T) s := by
  have hm : AnalyticOnNhd ℂ (fun z => 2*mell T z) (bandM 0 (1/4)) := by
    apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
    apply DifferentiableOn.const_mul
    apply (mell_holo ht).mono
    intro z hz
    rcases hz with ⟨h₀,h₁⟩
    constructor <;> linarith
  have hz : (15/64:ℂ) ∈ bandM 0 (1/4) := by norm_num [bandM]
  have heq : (fun z => 2*mell T z) =ᶠ[𝓝 (15/64:ℂ)] lM T := by
    filter_upwards [(band_open (7/32) (1/4)).mem_nhds
      (show (15/64:ℂ) ∈ bandM (7/32) (1/4) by norm_num [bandM])] with z h
    rw [ordinary_bk ht sp h]
    exact log_to_line _ _
  have h := hm.eqOn_of_preconnected_of_eventuallyEq (physical_analytic ht)
    (band_convex _ _).isPreconnected hz heq
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  exact (h (show s ∈ bandM 0 (1/4) from hs)).trans (log_to_line _ _).symm

theorem construct_bk6 (sp : BK313) : BK6Input := by
  intro T ht _
  exact ⟨kernel_smooth ht,moved_four ht,mell_holo ht,positive_abs ht (by norm_num) (by norm_num),
    bk_positive ht sp⟩

set_option maxRecDepth 14000 in
theorem kernel_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
    (_raw : Corrected (a.attach st.build (from_positive st.build (construct_bk6 sp).feed)).lib sgn cutoff)
    (_grade : Graded (a.attach st.build (from_positive st.build (construct_bk6 sp).feed)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact original_eight heps mother g K G W D₀ hk hw hD q₀ st (construct_bk6 sp) sp

end Spec

end Estimate
end MX19
