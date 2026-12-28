import Mathlib.Analysis.Real.Pi.Bounds
import Ode40
import TailK40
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

theorem barrier40 (l : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ s ≥ A, 0 ≤ potential40 l s := by
  refine ⟨|l|+1,by positivity,?_⟩
  intro s hs
  have b : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [potential40,sub_nonneg,div_le_iff₀ (by positivity)]
  have e : 1 ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  exact (show l ≤ s^2 by nlinarith [le_abs_self l,abs_nonneg l]).trans
    (le_mul_of_one_le_left (by positivity) e)

namespace Eq40

theorem tail (f : Eq40 l u) (ha : 0 < a) (q : ∀ s ≥ a, 0 ≤ potential40 l s)
    (z : u a = 0) (d : Small40 u) : ∀ t ≥ a, u t = 0 := by
  let J := fun s => Inner.inner ℝ (u s) (deriv u s)
  have j (s : ℝ) (hs : a ≤ s) : HasDerivAt J
      (potential40 l s * ‖u s‖^2 + ‖deriv u s‖^2) s := by
    have h := ha.trans_le hs
    simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using
      ((f.one s h).hasDerivAt.inner ℝ (f.two s h))
  have dj : DifferentiableOn ℝ J (Ici a) := fun s hs =>
    (j s hs).differentiableAt.differentiableWithinAt
  have m : MonotoneOn J (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) dj.continuousOn (dj.mono interior_subset)
    intro s hs
    have e : a ≤ s := interior_subset hs
    rw [(j s e).deriv]
    exact add_nonneg (mul_nonneg (q s e) (sq_nonneg _)) (sq_nonneg _)
  have b (s : ℝ) (hs : a ≤ s) := (f.one s (ha.trans_le hs)).hasDerivAt.norm_sq
  have dn : DifferentiableOn ℝ (fun s => ‖u s‖^2) (Ici a) := fun s hs =>
    (b s hs).differentiableAt.differentiableWithinAt
  have mn : MonotoneOn (fun s => ‖u s‖^2) (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) dn.continuousOn (dn.mono interior_subset)
    intro s hs
    have e : a ≤ s := interior_subset hs
    rw [(b s e).deriv]
    have za : J a = 0 := by simp [J,z]
    have mm : J a ≤ J s := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr e) e
    rw [za] at mm
    exact mul_nonneg (by norm_num) mm
  intro t ht
  by_contra ne
  obtain ⟨s,h,g⟩ := d t _ (norm_pos_iff.mpr ne)
  have e : ‖u t‖^2 ≤ ‖u s‖^2 := mn ht (ht.trans h.le) h.le
  nlinarith [norm_nonneg (u s)]

theorem vanishing (f : Eq40 l u) (ha : 0 < a) (q : ∀ s ≥ a, 0 ≤ potential40 l s)
    (z : u a = 0) (d : Small40 u) (ht : 0 < t) : u t = 0 := by
  have w := f.tail ha q z d
  have e : u =ᶠ[𝓝 (a+1)] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds (by linarith : a < a+1)] with s hs
    exact w s (le_of_lt hs)
  exact f.initial (by linarith : 0 < a+1) (w _ (by linarith))
    ((hasDerivAt_const (a+1) (0:ℂ)).congr_of_eventuallyEq e).deriv ht

theorem compare (f : Eq40 l u) (g : Eq40 l v) (d : Tendsto u atTop (𝓝 0))
    (e : Small40 v) (w : ∃ t, 0 < t ∧ v t ≠ 0) :
    ∃ c : ℂ, ∀ t, 0 < t → u t = c * v t := by
  obtain ⟨a,ha,q⟩ := barrier40 l
  have b : v a ≠ 0 := by
    obtain ⟨t,ht,nz⟩ := w
    exact fun z => nz (g.vanishing ha q z e ht)
  refine ⟨u a / v a,?_⟩
  intro t ht
  have y := (f.combine g 1 (u a / v a)).vanishing ha q
    (by simp [div_mul_cancel₀ _ b]) (e.mix d _ _) ht
  simpa only [one_mul,sub_eq_zero] using y
end Eq40

end Spec
end Estimate
end MX19
