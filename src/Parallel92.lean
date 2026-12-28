import Final91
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


variable {l a b : ℝ} {u v : ℝ → ℝ}
theorem wrons (h : Sol37 l a u) (j : Sol37 l b v) {s : ℝ} (e : 0<s) :
    deriv u s * v s - u s * deriv v s = 0 := by
  apply const_lim (u:=fun t => deriv u t*v t-u t*deriv v t) _ _ e
  · intro t ht
    convert! ((h.eqn t ht).mul (j.diff t ht).hasDerivAt).sub
      ((h.diff t ht).hasDerivAt.mul (j.eqn t ht)) using 1
    ring
  simpa using (h.slope.mul (tends37 j.mass)).sub ((tends37 h.mass).mul j.slope)

theorem parallel (h : Sol37 l a u) (j : Sol37 l b v) (nb : b≠0)
    {d : ℝ} (w : ∀ t ∈ Ioo (0:ℝ) d, v t ≠ 0) {s : ℝ} (e : s ∈ Ioo (0:ℝ) d) :
    u s = (a/b)*v s := by
  let g (t : ℝ) := u t / v t
  have t (x : ℝ) (hx : x ∈ Ioo (0:ℝ) d) : HasDerivAt g 0 x := by
    have z := (h.diff x hx.1).hasDerivAt.div (j.diff x hx.1).hasDerivAt (w x hx)
    rw [wrons h j hx.1,zero_div] at z
    exact z
  have p : Tendsto g (𝓝[>] 0) (𝓝 (a/b)) := by
    apply (h.mass.div j.mass nb).congr'
    filter_upwards [Ioo_mem_nhdsGT (e.1.trans e.2)] with x hx
    exact div_div_div_cancel_right₀ hx.1.ne' _ _
  apply (div_eq_iff (w s e)).mp
  refine tendsto_nhds_unique tendsto_const_nhds (p.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (e.1.trans e.2)] with x hx
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (t y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (t y hy).deriv) hx e

theorem scalar_ball {f : ℂ → ℝ} {z : ℍ} (h : PDE37 l f) (e : f z≠0) :
    ∃ d : ℝ, 0<d ∧ ∀ g : ℂ → ℝ, PDE37 l g → ∀ w : ℍ, ∀ t ∈ Ioo (0:ℝ) d,
      B37 (onH37 g) w t = (g w/f z)*B37 (onH37 f) z t := by
  have nb : 2*π*onH37 f z ≠ 0 := mul_ne_zero (by positivity) e
  obtain ⟨d,v,w⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((h.ball z).mass.eventually (eventually_ne_nhds nb))
  refine ⟨d,v,fun g a y t hy => ?_⟩
  have q := parallel (a.ball y) (h.ball z) nb (fun x hx => fun eq => w hx (by rw [eq,zero_div])) hy
  rw [q,mul_div_mul_left _ _ (by positivity : 2*π ≠ 0)]
  rfl
end MX92
