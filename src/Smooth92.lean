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

def Sm (f : ℂ → ℝ) := ∀ x : ℂ, H37 x → ContDiffAt ℝ ∞ f x
def wrap (f : ℍ → ℝ) (x : ℂ) := if h : 0<x.im then f ⟨x,h⟩ else 0
@[simp] theorem wrap_val (f : ℍ → ℝ) (z : ℍ) : wrap f z = f z :=
  dif_pos (show 0<(z:ℂ).im from z.im_pos)
@[simp] theorem wrap_fn (f : ℍ → ℝ) : onH37 (wrap f) = f := funext (wrap_val f)

variable {f g : ℂ → ℝ} {x : ℂ}
theorem hnhds (a : H37 x) : ∀ᶠ w in 𝓝 x, H37 w :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds a
theorem lift_eq {p : ℍ → ℝ} {z : ℍ} (h : p =ᶠ[𝓝 z] onH37 f) :
    wrap p =ᶠ[𝓝 (z:ℂ)] f := by
  have q := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
  rw [←q]
  exact eventually_map.mpr (h.mono fun w hw => (wrap_val p w).trans hw)

theorem Sm.cont (h : Sm f) : Continuous (onH37 f) :=
  continuous_iff_continuousAt.mpr fun w =>
    (h w w.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
theorem Sm.lo (h : Sm f) (x) (a : H37 x) : ContDiffAt ℝ 2 f x :=
  (h x a).of_le (WithTop.coe_le_coe.mpr le_top)
theorem Sm.df (h : Sm f) (a : H37 x) : DifferentiableAt ℝ f x :=
  (h.lo x a).differentiableAt (by norm_num)
theorem Sm.pd (h : Sm f) (v : ℂ) : Sm (partial37 v f) := fun x hx =>
  ((h x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
theorem Sm.lp (h : Sm f) : Sm (laplace37 f) := by
  intro x hx
  exact ((Complex.imCLM.contDiff.contDiffAt.pow 2).neg).mul
    ((((h.pd 1).pd 1) x hx).add (((h.pd Complex.I).pd Complex.I) x hx))
theorem Sm.mul (h : Sm f) (t : Sm g) : Sm (fun x => f x * g x) :=
  fun x a => (h x a).mul (t x a)
theorem Sm.mm (h : Sm f) (z : ℍ) :
    moment (onH37 f) (onH37 (laplace37 f)) z :=
  general h.lo h.cont h.lp.cont z

theorem eqpd (h : f =ᶠ[𝓝 x] g) (v : ℂ) : partial37 v f =ᶠ[𝓝 x] partial37 v g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  rw [partial37,partial37,Filter.EventuallyEq.fderiv_eq hy]

theorem eqlp (h : f =ᶠ[𝓝 x] g) : laplace37 f x = laplace37 g x := by
  rw [laplace37,laplace37,(eqpd (eqpd h 1) 1).eq_of_nhds,
    (eqpd (eqpd h Complex.I) Complex.I).eq_of_nhds]

theorem prod_d (a : Sm f) (b : Sm g) (e : H37 x) (v : ℂ) :
    partial37 v (fun w => f w*g w) x = f x*partial37 v g x + g x*partial37 v f x := by
  unfold partial37
  rw [fderiv_fun_mul (a.df e) (b.df e)]
  simp [mul_comm,add_comm]

theorem prod_dd (a : Sm f) (b : Sm g) (e : H37 x) (v : ℂ) :
    partial37 v (partial37 v (fun w => f w*g w)) x =
    f x*partial37 v (partial37 v g) x + g x*partial37 v (partial37 v f) x +
      2*partial37 v f x*partial37 v g x := by
  have t := eqpd (f:=partial37 v (fun w => f w*g w))
    (g:=fun w => f w*partial37 v g w + g w*partial37 v f w)
    ((hnhds e).mono (fun _ hy => prod_d a b hy v)) v
  rw [t.eq_of_nhds]
  have m := prod_d a (b.pd v) e v
  have l := prod_d b (a.pd v) e v
  change fderiv ℝ (fun w => f w * partial37 v g w + g w * partial37 v f w) x v = _
  rw [fderiv_fun_add ((a.mul (b.pd v)).df e) ((b.mul (a.pd v)).df e)]
  rw [ContinuousLinearMap.add_apply]
  change partial37 v (fun w => f w*partial37 v g w) x + partial37 v (fun w => g w*partial37 v f w) x = _
  rw [m,l]
  ring

def pair (f g : ℂ → ℝ) (z : ℍ) := (z.im * partial37 1 f z)*(z.im * partial37 1 g z) +
    (z.im * partial37 Complex.I f z)*(z.im * partial37 Complex.I g z)

theorem product (a : Sm f) (b : Sm g) (z : ℍ) :
    laplace37 (fun x => f x * g x) z =
      f z*laplace37 g z + g z*laplace37 f z - 2 * pair f g z := by
  have t : H37 z := z.im_pos
  rw [laplace37,prod_dd a b t,prod_dd a b t,laplace37,laplace37,pair,UpperHalfPlane.coe_im]
  ring
end MX92
