import Area91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {a s l : ℝ} {y : ℝ → ℝ}

theorem increasing (h : Tendsto y (𝓝[>] 0) (𝓝 a)) (d : ∀ t, 0<t →
    ∃ v, HasDerivAt y v t ∧ 0 ≤ v) (e : 0<s) : a ≤ y s := by
  have i : DifferentiableOn ℝ y (Ioi 0) := fun t ht =>
    (d t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have q : MonotoneOn y (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) i.continuousOn (i.mono interior_subset)
    intro t ht
    obtain ⟨v,j,b⟩ := d t (interior_subset ht)
    rw [j.deriv]
    exact b
  apply le_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT e] with t ht
  exact q ht.1 e ht.2.le

theorem submean (u : Sol37 l a y) (b : l ≤ 0) (e : 0<s) : a^2 ≤ (y s/s)^2 := by
  have v (t : ℝ) (h : 0<t) : 0 ≤ y t * (deriv y t - y t/t) := by
    have z := (tends37 u.mass).mul (u.slope.sub u.mass)
    rw [zero_mul] at z
    refine increasing (y:=fun x => y x * (deriv y x - y x/x)) z (fun x hx => ?_) h
    have d := (u.diff x hx).hasDerivAt
    refine ⟨(deriv y x-y x/x)^2 + (-l)*(y x/x)^2*x/(x+2),?_,?_
      ⟩
    · convert! d.mul ((u.eqn x hx).sub (d.div (hasDerivAt_id' x) hx.ne')) using 1
      simp only [Pi.sub_apply,Pi.div_apply]
      field_simp
      ring
    · have := neg_nonneg.mpr b
      positivity
  apply increasing (u.mass.pow 2) _ e
  intro t ht
  refine ⟨2*(y t * (deriv y t - y t/t))/t^2,?_,by have := v t ht; positivity⟩
  convert! (((u.diff t ht).hasDerivAt.div (hasDerivAt_id' t) ht.ne').pow 2) using 1
  norm_num [Pi.div_apply]
  field_simp
end MX91
