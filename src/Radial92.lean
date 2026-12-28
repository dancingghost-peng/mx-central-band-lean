import Mix92
import Mathlib.Analysis.Calculus.BumpFunction.Basic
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

open UpperHalfPlane

abbrev Bump := ContDiffBump (0:ℝ)
def U (y x : ℂ) :=
  ((x.re-y.re)^2+y.im^2)/(2*y.im*x.im) + x.im/(2*y.im) - 1
def kernel (b : Bump) (x y : ℂ) := b (U y x)
def S (b : Bump) (a : ℍ → ℝ) := mix a (kernel b)
def rad (b : Bump) := r37 b.rOut

variable {a : ℍ → ℝ} {x : ℂ}
theorem dist_lt {s : ℝ} (e : 0<s) {z w : ℍ} (h : u37 z w < s) :
    dist w z < r37 s := by
  change w ∈ ball37 z s at h
  rwa [ball37eq z e,Metric.mem_ball] at h

theorem kernel_eq (b : Bump) (z w : ℍ) : kernel b z w = b (u37 z w) := by
  change b (U37 w z) = _
  rw [U37eq,u37,u37,dist_comm]

theorem kernel_ne (b : Bump) {z w : ℍ} (h : kernel b z w ≠ 0) :
    dist w z < rad b := by
  apply dist_lt b.rOut_pos
  by_contra v
  rw [kernel_eq,b.zero_of_le_dist (by rw [dist_zero_right,Real.norm_of_nonneg (u37pos _ _)];exact le_of_not_gt v)] at h
  exact h rfl

@[local fun_prop] theorem cd_re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
@[local fun_prop] theorem cd_im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff

theorem smooth_U (z : ℍ) : Sm (U37 z) := by
  intro x h
  have a := z.im_ne_zero
  have t : x.im ≠ 0 := ne_of_gt h
  unfold U37
  fun_prop (disch:=simp [a,t])

theorem family (b : Bump) : Family (kernel b) := by
  constructor
  · intro x y hx hy
    have l : x.im ≠ 0 := ne_of_gt hx
    have j : y.im ≠ 0 := ne_of_gt hy
    apply (b.contDiffAt (n:=⊤)).comp (f:=fun v : ℂ × ℂ => U v.2 v.1) (x,y)
    unfold U
    fun_prop (disch:=simp [l,j])
  intro x h
  let z : ℍ := ⟨x,h⟩
  refine ⟨Metric.closedBall z (rad b+1),isCompact_closedBall _ _,?_⟩
  change ∀ᶠ u in 𝓝 (z:ℂ), _
  rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
  apply eventually_map.mpr
  filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
  intro y hy
  by_contra j
  exact hy ((dist_triangle y w z).trans (add_le_add (kernel_ne b j).le (Metric.mem_ball.mp hw).le))

theorem u_dd (b : Bump) (z : ℍ) {v : ℂ} {r q : ℂ → ℝ}
    (j : Jet37 (U37 z) r q v) (e : H37 x) :
    partial37 v (partial37 v (fun w => b (U37 z w))) x =
      deriv (deriv b) (U37 z x)*(r x)^2 + deriv b (U37 z x) * q x := by
  have d : Sm (fun w => b (U37 z w)) :=
    fun y h => (b.contDiffAt (n:=⊤)).comp y (smooth_U z _ h)
  have c : Differentiable ℝ b := (b.contDiff (n:=⊤)).differentiable (by simp)
  have m : ContDiff ℝ ∞ (deriv b) := ContDiff.deriv' (n:=∞) (by simpa using (b.contDiff (n:=⊤)))
  have i (w : ℂ) (h : H37 w) :
      partial37 v (fun w => b (U37 z w)) w = deriv b (U37 z w)*r w := by
    have t := ((c _).hasDerivAt.comp (0:ℝ) (j.d0 w h))
    have u := (d.df h).hasFDerivAt.hasLineDerivAt v
    simp only [zero_smul,add_zero] at t
    exact HasDerivAt.unique u t
  rw [(eqpd (f:=partial37 v (fun w => b (U37 z w)))
    (g:=fun y => deriv b (U37 z y)*r y) ((hnhds e).mono (fun _ h => i _ h)) v).eq_of_nhds]
  have t := ((m.differentiable (by simp) _).hasDerivAt.comp (0:ℝ) (j.d0 x e)).mul (j.d1 x e)
  simp only [Function.comp_apply,zero_smul,add_zero] at t
  have u := ((d.pd v).df e).hasFDerivAt.hasLineDerivAt v
  have h : HasLineDerivAt ℝ (fun y => deriv b (U37 z y)*r y)
      (partial37 v (partial37 v (fun w => b (U37 z w))) x) x v :=
    u.congr_of_eventuallyEq ((hnhds e).mono fun _ h => (i _ h).symm)
  rw [←(eqpd (f:=partial37 v (fun w => b (U37 z w)))
    (g:=fun y => deriv b (U37 z y)*r y) ((hnhds e).mono (fun _ h => i _ h)) v).eq_of_nhds]
  exact (HasDerivAt.unique h t).trans (by ring)

def testK (b : Bump) (z : ℍ) (w : ℂ) := b (U37 z w)

theorem k_lap (b : Bump) (z w : ℍ) :
    laplace37 (testK b z) w =
      -(deriv (deriv b) (u37 z w)*(u37 z w*(u37 z w+2)) +
        deriv b (u37 z w)*(2*(u37 z w+1))) := by
  have e : H37 w := w.im_pos
  obtain ⟨q,h⟩ := gradient37 z w e
  unfold testK
  rw [laplace37,u_dd b z (U37x z) e,u_dd b z (U37y z) e,← U37eq]
  linear_combination -deriv (deriv b) (U37 z w)*q - deriv b (U37 z w)*h
end MX92
