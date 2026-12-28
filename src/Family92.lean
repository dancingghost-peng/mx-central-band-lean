import Weak92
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℍ → ℝ} {x : ℂ} {f : ℂ → ℂ → E}

structure Family (f : ℂ → ℂ → E) : Prop where
  smooth : ∀ x y, H37 x → H37 y → ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)
  loc : ∀ x, H37 x → ∃ K : Set ℍ, IsCompact K ∧
    ∀ᶠ z in 𝓝 x, ∀ y : ℍ, y ∉ K → f z y = 0

def df (f : ℂ → ℂ → E) (x y : ℂ) := fderiv ℝ (fun u => f u y) x
def mix (a : ℍ → ℝ) (f : ℂ → ℂ → E) (x : ℂ) := ∫ y : ℍ, a y • f x y

theorem Family.left (h : Family f) (hx : H37 x) (y : ℍ) :
    ContDiffAt ℝ ∞ (fun u => f u y) x :=
  (h.smooth x y hx y.im_pos).comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem Family.rt (h : Family f) (hx : H37 x) : Continuous (fun y : ℍ => f x y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (h.smooth x y hx y.im_pos).continuousAt.comp (f:=fun w : ℍ => (x,(w:ℂ))) (x:=y)
    (continuousAt_const.prodMk UpperHalfPlane.continuous_coe.continuousAt)

theorem Family.next (h : Family f) : Family (df f) := by
  constructor
  · intro z w hz hw
    let L := ContinuousLinearMap.inl ℝ ℂ ℂ
    have i (u v : ℂ) (a : H37 u) (b : H37 v) :
        df f u v = (fderiv ℝ (Function.uncurry f) (u,v)).comp L := by
      have t := ((h.smooth u v a b).differentiableAt (by simp)).hasFDerivAt
      have l : HasFDerivAt (fun x : ℂ => (x,v)) L u :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const v u)
      exact (t.comp u l).fderiv
    have j := (h.smooth z w hz hw).fderiv_right (m:=∞) (by simp)
    apply (j.clm_comp (contDiffAt_const (c:=L))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (hnhds hz),continuousAt_snd (hnhds hw)] with x hx hy
    exact i _ _ hx hy
  intro z hz
  obtain ⟨K,c,b⟩ := h.loc z hz
  refine ⟨K,c,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr b] with u t
  intro y hy
  have e : (fun x => f x y) =ᶠ[𝓝 u] fun _ => 0 := t.mono fun _ i => i y hy
  rw [df,e.fderiv_eq]
  simp

theorem Family.int (h : Family f) (hx : H37 x) (i : LocallyIntegrable a volume) :
    Integrable (fun y : ℍ => a y • f x y) := by
  obtain ⟨K,c,v⟩ := h.loc x hx
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((i.smul_continuous (h.rt hx)).integrableOn_isCompact c)
    (fun y hy => by rw [v.self_of_nhds y hy,smul_zero])

theorem Family.dom (h : Family f) (hx : H37 x) (i : LocallyIntegrable a volume) :
    ∃ V ∈ 𝓝 x, ∃ B : ℍ → ℝ, Integrable B ∧
    ∀ y : ℍ, ∀ u ∈ V, ‖a y • f u y‖ ≤ B y := by
  obtain ⟨K,c,v⟩ := h.loc x hx
  obtain ⟨V,⟨m,t⟩,b⟩ := (compact_basis_nhds x).mem_iff.mp ((hnhds hx).and v)
  have q : ContinuousOn (fun p : ℂ × ℍ => f p.1 p.2) (V ×ˢ K) := by
    intro p hp
    exact ((h.smooth _ _ (b hp.1).1 p.2.im_pos).continuousAt.comp (f:=fun w : ℂ × ℍ => (w.1,(w.2:ℂ))) (x:=p)
      (continuousAt_fst.prodMk (UpperHalfPlane.continuous_coe.comp continuous_snd).continuousAt)).continuousWithinAt
  obtain ⟨A,j⟩ := (t.prod c).exists_bound_of_continuousOn q
  refine ⟨V,m,K.indicator (fun y => ‖a y‖*A),
    (integrable_indicator_iff c.measurableSet).mpr ((i.integrableOn_isCompact c).norm.mul_const _),?_⟩
  intro y u hu
  rw [norm_smul]
  by_cases e : y ∈ K
  · rw [indicator_of_mem e]
    exact mul_le_mul_of_nonneg_left (j (u,y) ⟨hu,e⟩) (norm_nonneg _)
  rw [indicator_of_notMem e,(b hu).2 y e,norm_zero,mul_zero]
end MX92
