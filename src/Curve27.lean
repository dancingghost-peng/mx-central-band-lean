import Edge27
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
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
def bandM (a b : ℝ) := {z : ℂ | z.re ∈ Set.Ioo a b}
theorem band_open (a b : ℝ) : IsOpen (bandM a b) := isOpen_Ioo.preimage Complex.continuous_re
theorem band_convex (a b : ℝ) : Convex ℝ (bandM a b) :=
  (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)
def lM (T : ℝ) (s : ℂ) := ∫ x, logM T s x
def dM (T : ℝ) (s : ℂ) (x : ℝ) := logM T s x * (x/2:ℂ)

theorem diff_log (T x : ℝ) (s : ℂ) :
    HasDerivAt (fun z => logM T z x) (dM T s x) s := by
  simpa [dM,logM,mul_assoc] using
    ((((hasDerivAt_id' s).mul_const (x:ℂ)).div_const 2).cexp.const_mul (logKernel T x))

theorem middle_norm {a b δ : ℝ} {z : ℂ} (h : z ∈ bandM (a+δ) (b-δ)) (T x : ℝ) :
    ‖logM T z x‖ * Real.exp (δ*|x|/2) ≤ ‖logM T a x‖ + ‖logM T b x‖ := by
  rcases h with ⟨ha,hb⟩
  rw [logM_norm,logM_norm,logM_norm,mul_assoc,← Real.exp_add,Complex.ofReal_re,Complex.ofReal_re]
  rcases le_total x 0 with hn|hn
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [abs_of_nonpos hn]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [abs_of_nonneg hn]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith

theorem analytic_log {a b T : ℝ} (hc : Continuous (logKernel T))
    (ha : Integrable (logM T a)) (hb : Integrable (logM T b)) :
    AnalyticOnNhd ℂ (lM T) (bandM a b) := by
  apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
  intro s hs
  suffices DifferentiableAt ℂ (lM T) s from this.differentiableWithinAt
  let δ := min (s.re-a) (b-s.re) / 2
  have h : 0 < δ := by
    rcases hs with ⟨h₁,h₂⟩; unfold δ; exact half_pos (lt_min (by linarith) (by linarith))
  have hn : s ∈ bandM (a+δ) (b-δ) := by
    have h₁ := min_le_left (s.re-a) (b-s.re)
    have h₂ := min_le_right (s.re-a) (b-s.re)
    constructor <;> unfold δ at * <;> linarith
  have cm : ∀ z, Continuous (logM T z) := fun z => by unfold logM;fun_prop
  have h0 : Integrable (logM T s) := by
    apply (ha.norm.add hb.norm).mono' (cm _).aestronglyMeasurable
    filter_upwards with x
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity :
      0 ≤ δ*|x|/2))).trans (middle_norm hn T x)
  have h1 : Continuous (dM T s) := by unfold dM;fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((band_open _ _).mem_nhds hn) (Eventually.of_forall (fun z => (cm z).aestronglyMeasurable))
    h0 (F':=dM T) h1.aestronglyMeasurable ?_ ((ha.norm.add hb.norm).div_const δ)
    (Eventually.of_forall (fun x z _ => diff_log T x z))).2.differentiableAt
  filter_upwards with x
  intro z hz
  rw [dM,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (le_div_iff₀ h).mpr
  rw [mul_assoc,show |x| / 2 * δ = δ*|x|/2 by ring]
  exact (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) (norm_nonneg _)).trans (middle_norm hz T x)

end Spec

end Estimate
end MX19
