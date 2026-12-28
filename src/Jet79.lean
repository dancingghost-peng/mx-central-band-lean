import Cut79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open scoped Topology ContDiff
theorem same_deriv {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  have hh : iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [iteratedDeriv_succ,iteratedDeriv_succ]
      exact ih.deriv
  exact hh.eq_of_nhds

theorem transition_jet (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |iteratedDeriv k smoothTransition x| ≤ C := by
  have h : ContDiff ℝ k smoothTransition := smoothTransition.contDiff
  obtain ⟨L,hl⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv' k).continuousOn
  refine ⟨max 1 L,le_max_left ..,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · have he : smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact smoothTransition.zero_of_nonpos hy.le
    rw [same_deriv he k,iteratedDeriv_const]
    simp
  rcases le_or_gt x 1 with h1|h1
  · rw [←Real.norm_eq_abs]
    exact (hl x ⟨hx,h1⟩).trans (le_max_right ..)
  have he : smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds h1] with y hy
    exact smoothTransition.one_of_one_le hy.le
  rw [same_deriv he k,iteratedDeriv_const]
  split
  · rw [abs_one];exact le_max_left ..
  rw [abs_zero];exact le_trans zero_le_one (le_max_left ..)

theorem affine (k : ℕ) (u v x : ℝ) :
    iteratedDeriv k (fun y => smoothTransition (u+v*y)) x =
    v^k * iteratedDeriv k smoothTransition (u+v*x) := by
  have ha : ContDiff ℝ k (fun z => smoothTransition (u+z)) :=
    smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have he := congrFun (iteratedDeriv_comp_const_mul ha v) x
  simp only [iteratedDeriv_comp_const_add] at he
  exact he

end MX79

