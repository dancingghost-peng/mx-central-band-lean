import Twist45
import Mathlib.Analysis.MellinInversion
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open MX18
structure Window46 (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  low : ∀ x : ℝ, x < 1/4 → w x = 0
  high : ∀ x : ℝ, 4 < x → w x = 0

def g46 (w : ℝ → ℝ) (x : ℝ) : ℂ := w (x^2)
theorem Window46.sm (W : Window46 w) : ContDiff ℝ ∞ (g46 w) := by
  have h := W.smooth
  have c : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold g46
  fun_prop

theorem Window46.logSupport (W : Window46 w) :
    HasCompactSupport (fun u : ℝ => g46 w (Real.exp (-u))) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-Real.log 2) (b:=Real.log 2))
  intro x hx
  change g46 w (Real.exp (-x)) ≠ 0 at hx
  constructor
  · by_contra! h
    have t : 2 < Real.exp (-x) := by
      calc
        _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < _ := Real.exp_lt_exp.mpr (by linarith)
    exact hx (by simp [g46,W.high _ (by nlinarith : 4 < (Real.exp (-x))^2)])
  by_contra! h
  have t : Real.exp (-x) < 1/2 := by
    rw [Real.exp_neg,one_div]
    exact inv_lt_inv₀ (by positivity) (by norm_num) |>.mpr (by
      simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using (Real.exp_lt_exp.mpr h))
  exact hx (by simp [g46,W.low _ (by nlinarith [Real.exp_pos (-x)] : (Real.exp (-x))^2 < 1/4)])

def Window46.test (W : Window46 w) : Test where
  f u := g46 w (Real.exp (-u))
  sm := by have := W.sm; fun_prop
  cp := W.logSupport

open Asymptotics in
theorem Window46.mellin (W : Window46 w) (s : ℂ) :
    MellinConvergent (g46 w) s ∧ DifferentiableAt ℂ (_root_.mellin (g46 w)) s := by
  have l : LocallyIntegrableOn (g46 w) (Set.Ioi 0) volume := W.sm.continuous.continuousOn.locallyIntegrableOn (μ:=volume) measurableSet_Ioi
  have a : g46 w =O[atTop] fun x : ℝ => x ^ (-(s.re+1)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (2:ℝ)] with x h
    simp [g46,W.high _ (by nlinarith : 4 < x^2)]
  have b : g46 w =O[𝓝[>] (0:ℝ)] fun x : ℝ => x ^ (-(s.re-1)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with x h t
    change 0 < x at h
    change x < 1/2 at t
    simp [g46,W.low _ (by nlinarith : x^2 < 1/4)]
  exact ⟨mellinConvergent_of_isBigO_rpow l a (by linarith) b (by linarith),
     mellin_differentiableAt_of_isBigO_rpow l a (by linarith) b (by linarith)⟩

end Spec
end Estimate
end MX19
