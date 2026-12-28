import Point91
import Solution37
import Balance37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

def moment (f g : ℍ → ℝ) (z : ℍ) :=
  ∀ s : ℝ, 0 < s → 6*(s*(s+2))*M37 1 f z s -
    18*(s+1)*M37 2 f z s + (12*M37 3 f z s + M37 3 g z s) = 0
variable {s : ℝ}
section
variable {f : ℂ → ℝ}
theorem jets (a : ∀ x, H37 x → ContDiffAt ℝ 2 f x) (v : ℂ) : Jet37 f (partial37 v f)
    (partial37 v (partial37 v f)) v := by
  have d (x : ℂ) (hx : H37 x) : ContDiffAt ℝ 1 (partial37 v f) x :=
    ((a x hx).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  refine ⟨fun x hx => (a x hx).continuousAt, fun x hx => (d x hx).continuousAt,?_,?_,?_⟩
  · intro x hx
    exact ((d x hx).fderiv_right (m:=0) (by norm_num) |>.clm_apply
      (contDiffAt_const (c:=v))).continuousAt
  · intro x hx
    exact ((a x hx).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v
  intro x hx
  exact (d x hx).differentiableAt_one.hasFDerivAt.hasLineDerivAt v


theorem calcLap (z w : ℍ) (s : ℝ) {b d : ℂ → ℝ}
    (t : ∀ x, H37 x → -(x.im^2)*(b x+d x) = laplace37 f x) :
    w.im^2 * sum37 z s f b d w =
      6*(s*(s+2))*K37 1 (onH37 f) z s w -
      18*(s+1)*K37 2 (onH37 f) z s w +
      (12*K37 3 (onH37 f) z s w + K37 3 (onH37 (laplace37 f)) z s w) := by
  have h : H37 w := w.im_pos
  obtain ⟨i,j⟩ := gradient37 z w h
  have b₀ := t w h
  rw [UpperHalfPlane.coe_im] at i j b₀
  simp only [sum37,cut37,second37,if_pos h,K37,onH37,← U37eq,cap37]
  split
  · linear_combination
      6 * (s-U37 z w) * f w * i -
      3 * (s-U37 z w)^2 * f w * j + (s-U37 z w)^3 * b₀
  ring


theorem general (a : ∀ x, H37 x → ContDiffAt ℝ 2 f x) (c : Continuous (onH37 f))
    (u : Continuous (onH37 (laplace37 f))) (z : ℍ) :
    moment (onH37 f) (onH37 (laplace37 f)) z := by
  intro s e
  have j := zero37 z e (jets a 1) (jets a Complex.I)
  simp_rw [calcLap (f:=f) z _ s (fun _ _ => rfl)] at j
  have v := K37int c z e
  have a₁ := (v 1).const_mul (6*(s*(s+2)))
  have a₂ := (v 2).const_mul (18*(s+1))
  have a₃ := (v 3).const_mul 12
  have a₄ := K37int u z e 3
  have t := (integral_add (a₁.sub a₂) (a₃.add a₄)).symm.trans j
  simp only [Pi.sub_apply,Pi.add_apply] at t
  rw [integral_add a₃ a₄,integral_sub a₁ a₂,integral_const_mul,integral_const_mul,
    integral_const_mul] at t
  exact t
end

variable {f g : ℍ → ℝ} {z : ℍ}
theorem two (c : Continuous f) (u : Continuous g) (h : moment f g z) (e : 0 < s) :
    2*(s*(s+2))*B37 f z s - 8*(s+1)*M37 1 f z s + (6*M37 2 f z s + M37 2 g z s) = 0 := by
  have t := ((((quad37 s).const_mul 6).mul (mOne37 c z e)).sub
    ((((hasDerivAt_id' s).add_const 1).const_mul 18).mul (mTwo37 c z e))).add
      (((mThree37 c z e).const_mul 12).add (mThree37 u z e))
  have b := zeroDer37 e t h
  linear_combination (1/3)*b

theorem diff (c : Continuous f) (u : Continuous g) (h : moment f g z) (e : 0 < s) :
    DifferentiableAt ℝ (B37 f z) s := by
  have t := (((((hasDerivAt_id' s).add_const 1).const_mul 8).mul (mOne37 c z e)).sub
    (((mTwo37 c z e).const_mul 6).add (mTwo37 u z e))).div ((quad37 s).const_mul 2) (by positivity)
  apply t.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds e] with r hr
  change 0 < r at hr
  refine (eq_div_iff (by positivity)).mpr ?_
  dsimp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  linear_combination two c u h hr

theorem oneEq (c : Continuous f) (u : Continuous g) (h : moment f g z) (e : 0 < s) :
    s*(s+2)*deriv (B37 f z) s - 2*(s+1)*B37 f z s + (2*M37 1 f z s + M37 1 g z s) = 0 := by
  have t := ((((quad37 s).const_mul 2).mul (diff c u h e).hasDerivAt).sub
    ((((hasDerivAt_id' s).add_const 1).const_mul 8).mul (mOne37 c z e))).add
      (((mTwo37 c z e).const_mul 6).add (mTwo37 u z e))
  have b := zeroDer37 e t (fun _ d => two c u h d)
  linear_combination (1/2)*b

theorem inhomogeneous (c : Continuous f) (u : Continuous g) (h : moment f g z) (e : 0 < s) :
    HasDerivAt (deriv (B37 f z)) (-(B37 g z s/s)/(s+2)) s := by
  have t := (((((hasDerivAt_id' s).add_const 1).const_mul 2).mul
    (diff c u h e).hasDerivAt).sub (((mOne37 c z e).const_mul 2).add (mOne37 u z e))).div (quad37 s)
      (by positivity)
  have r := oneEq c u h e
  have eq : deriv (B37 f z) =ᶠ[𝓝 s] (fun v =>
      (2*(v+1)*B37 f z v-(2*M37 1 f z v + M37 1 g z v))/(v*(v+2))) := by
    filter_upwards [Ioi_mem_nhds e] with v hv
    change 0 < v at hv
    rw [eq_div_iff (by positivity)]
    linear_combination oneEq c u h hv
  convert! t.congr_of_eventuallyEq eq using 1
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  field_simp
  linear_combination -2*(s+1)*r


theorem slope (c : Continuous f) (u : Continuous g) (h : moment f g z) :
    Tendsto (deriv (B37 f z)) (𝓝[>] 0) (𝓝 (2*π*f z)) := by
  have i : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := ((((i.add_const 1).const_mul 2).mul (center37 c z)).sub
    (((tiny37 c z).const_mul 2).add (tiny37 u z))).div (i.add_const 2) (by norm_num)
  have e : (2*((0:ℝ)+1)*(2*π*f z)-(2*0+0))/(0+2) = 2*π*f z := by ring
  rw [e] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp only [Pi.div_apply]
  field_simp
  linear_combination -oneEq c u h hs


end MX91
