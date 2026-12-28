import Family92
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℍ → ℝ} {x : ℂ} {f : ℂ → ℂ → E}

theorem Family.der (h : Family f) (hx : H37 x) (i : LocallyIntegrable a volume) :
    HasFDerivAt (mix a f) (mix a (df f) x) x := by
  obtain ⟨V,m,B,t,b⟩ := h.next.dom hx i
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x y => a y • f x (y:ℂ)) (F':=fun x y => a y • df f x (y:ℂ))
    (Filter.inter_mem m (hnhds hx))
    (by filter_upwards [hnhds hx] with u hu;exact (h.int hu i).aestronglyMeasurable)
    (h.int hx i) (h.next.int hx i).aestronglyMeasurable
    (Eventually.of_forall fun y u hu => b y u hu.1) t
  filter_upwards with y
  intro u hu
  exact ((h.left hu.2 y).differentiableAt (by simp)).hasFDerivAt.const_smul (a y)

theorem smooth_mix (i : LocallyIntegrable a volume) (h : Family f) (hx : H37 x) :
    ContDiffAt ℝ ∞ (mix a f) x := by
  have o : IsOpen {u | H37 u} := isOpen_lt continuous_const Complex.continuous_im
  apply ContDiffOn.contDiffAt _ (o.mem_nhds hx)
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun u hu => (h.der hu i).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun u hu => (h.der hu i).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih h.next).congr fun u hu => (h.der hu i).fderiv

def pd (v : ℂ) (r : ℂ → ℂ → ℝ) (x y : ℂ) := df r x y v
variable {r : ℂ → ℂ → ℝ}
theorem pd_family (h : Family r) (v : ℂ) : Family (pd v r) := by
  constructor
  · exact fun _ _ hx hy => (h.next.smooth _ _ hx hy).clm_apply contDiffAt_const
  intro z hz
  obtain ⟨K,c,u⟩ := h.next.loc z hz
  refine ⟨K,c,?_⟩
  filter_upwards [u] with w hw
  intro y hy
  rw [pd,hw y hy]
  rfl

theorem pd_mix (h : Family r) (v : ℂ) (i : LocallyIntegrable a volume) (hx : H37 x) :
    partial37 v (mix a r) x = mix a (pd v r) x := by
  rw [partial37,(h.der hx i).fderiv,mix,ContinuousLinearMap.integral_apply (h.next.int hx i)]
  rfl

theorem lap_mix (h : Family r) (i : LocallyIntegrable a volume) (hx : H37 x) :
    laplace37 (mix a r) x = ∫ y : ℍ, laplace37 (fun z => r z y) x * a y := by
  have d (v : ℂ) :
      partial37 v (partial37 v (mix a r)) x = mix a (pd v (pd v r)) x := by
    have w : partial37 v (mix a r) =ᶠ[𝓝 x] mix a (pd v r) :=
      (hnhds hx).mono fun _ b => pd_mix h v i b
    rw [(eqpd w v).eq_of_nhds,pd_mix (pd_family h v) v i hx]
  have j (v : ℂ) := (pd_family (pd_family h v) v).int hx i
  rw [laplace37,d,d,mix,mix,←integral_add (j 1) (j Complex.I),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change -(x.im^2)*(a y * partial37 1 (partial37 1 (fun z => r z y)) x +
    a y * partial37 Complex.I (partial37 Complex.I (fun z => r z y)) x) = _
  rw [laplace37]
  ring
end MX92
