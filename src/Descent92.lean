import Reg92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f g : ℂ → ℝ}

theorem lp_sum {ι : Type} (T : Finset ι) (a : ι → ℂ → ℝ) (b : ∀ i, Sm (a i))
    {x : ℂ} (hx : H37 x) :
    laplace37 (fun y => ∑ i ∈ T, a i y) x = ∑ i ∈ T, laplace37 (a i) x := by
  have p (v : ℂ) (w : ℂ) (hw : H37 w) (l : ι → ℂ → ℝ) (r : ∀ i, Sm (l i)) :
      partial37 v (fun y => ∑ i ∈ T, l i y) w = ∑ i ∈ T, partial37 v (l i) w := by
    unfold partial37
    rw [fderiv_fun_sum (fun i _ => (r i).df hw)]
    simp
  have j (v : ℂ) :
      partial37 v (partial37 v (fun y => ∑ i ∈ T, a i y)) x =
        ∑ i ∈ T, partial37 v (partial37 v (a i)) x := by
    rw [(eqpd (f:=partial37 v (fun y => ∑ i ∈ T, a i y))
      (g:=fun y => ∑ i ∈ T, partial37 v (a i) y)
      ((hnhds hx).mono (fun w hw => p v w hw a b)) v).eq_of_nhds]
    exact p v x hx _ fun i => (b i).pd v
  simp only [laplace37,j,←Finset.sum_add_distrib,Finset.mul_sum]

theorem compact_lp (c : Compact f) : Compact (laplace37 f) := by
  apply (show IsCompact (tsupport (onH37 f)) from c).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra i
  have j : onH37 f =ᶠ[𝓝 z] onH37 (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport (onH37 f)).isOpen_compl.mem_nhds i] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have e : f =ᶠ[𝓝 (z:ℂ)] (fun _ => 0) := by
    rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
    exact eventually_map.mpr j
  have t (v : ℂ) : partial37 v (fun _ => 0) = fun _ => 0 := by funext;simp [partial37]
  apply hz
  rw [onH37,eqlp e,laplace37,t,t,t,t]
  ring

theorem lp_project (n : ℕ) (a : Sm f) (h : Compact f) :
    onH37 (laplace37 (project n f)) = fold n (onH37 (laplace37 f)) := by
  funext z
  obtain ⟨T,t⟩ := local_sum n ((show IsCompact (tsupport (onH37 f)) from h).union
    (show IsCompact (tsupport (onH37 (laplace37 f))) from compact_lp h)) z
  let v (g : eff33 n) := wrap (fun w => f (g • w : ℍ))
  have d (g : eff33 n) : Sm (v g) := sm_move a g
  have e : fold n (onH37 f) =ᶠ[𝓝 z] onH37 (fun y => ∑ g ∈ T, v g y) := by
    apply (t _ (fun _ i => image_eq_zero_of_notMem_tsupport (fun w => i (.inl w)))).trans
    filter_upwards with w
    simp [onH37,v]
  have i := t (onH37 (laplace37 f)) (fun _ i => image_eq_zero_of_notMem_tsupport (fun w => i (.inr w)))
  rw [onH37,project,eqlp (lift_eq e),lp_sum T v d z.im_pos,i.eq_of_nhds]
  exact Finset.sum_congr rfl fun g _ => natural a (d g) g (fun w => wrap_val _ w) z
end MX92
