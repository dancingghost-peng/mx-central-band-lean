import Frame39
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

variable {l : ℝ}

theorem partialLin39 {f g : ℂ → ℝ} {x : ℂ}
    (u : DifferentiableAt ℝ f x) (w : DifferentiableAt ℝ g x) (r s : ℝ) (v : ℂ) :
    partial37 v (fun t => r * f t + s * g t) x =
      r * partial37 v f x + s * partial37 v g x := by
  unfold partial37
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
    ((u.hasFDerivAt.const_mul r).add (w.hasFDerivAt.const_mul s)).fderiv

theorem PDE37.lin39 {f g : ℂ → ℝ} (u : PDE37 l f) (w : PDE37 l g) (r s : ℝ) :
    PDE37 l (fun t => r * f t + s * g t) := by
  intro x hx
  refine ⟨(contDiffAt_const.mul (u x hx).1).add (contDiffAt_const.mul (w x hx).1),?_⟩
  have d {F : ℂ → ℝ} (a : PDE37 l F) (v : ℂ) : DifferentiableAt ℝ (partial37 v F) x :=
    (show ContDiffAt ℝ 1 (partial37 v F) x from
      ((a x hx).1.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have b (v : ℂ) : partial37 v (partial37 v (fun t => r * f t + s * g t)) x =
      r * partial37 v (partial37 v f) x + s * partial37 v (partial37 v g) x := by
    have e : partial37 v (fun t => r * f t + s * g t) =ᶠ[𝓝 x]
        (fun t => r * partial37 v f t + s * partial37 v g t) := by
      filter_upwards [H37near hx] with y hy
      exact partialLin39 ((u y hy).1.differentiableAt (by norm_num))
        ((w y hy).1.differentiableAt (by norm_num)) r s v
    rw [← partialLin39 (d u v) (d w v) r s v]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (e.fderiv_eq (𝕜:=ℝ))
  rw [laplace37,b,b]
  have a := (u x hx).2
  have c := (w x hx).2
  unfold laplace37 at a c
  linear_combination r * a + s * c

theorem Eigen37.add39 (u : Eigen37 l f) (w : Eigen37 l g) : Eigen37 l (f + g) := by
  have e (p : ℂ → ℝ) (a : ∀ z t, p (z+t) = p z + p t) :
      coord37 (f+g) p = fun z => 1 * coord37 f p z + 1 * coord37 g p z := by
    funext z
    unfold coord37
    split <;> simp [a]
  rw [Eigen37,e _ Complex.add_re,e _ Complex.add_im]
  exact ⟨u.1.lin39 w.1 1 1,u.2.lin39 w.2 1 1⟩

theorem Eigen37.smul39 (u : Eigen37 l f) (c : ℂ) : Eigen37 l (c • f) := by
  have a : coord37 (c • f) Complex.re =
      fun z => c.re * coord37 f Complex.re z + (-c.im) * coord37 f Complex.im z := by
    funext z
    unfold coord37
    split <;> simp [Complex.mul_re,sub_eq_add_neg]
  have b : coord37 (c • f) Complex.im =
      fun z => c.re * coord37 f Complex.im z + c.im * coord37 f Complex.re z := by
    funext z
    unfold coord37
    split <;> simp [Complex.mul_im]
  rw [Eigen37,a,b]
  exact ⟨u.1.lin39 u.2 _ _,u.2.lin39 u.1 _ _⟩

theorem zeroEigen39 (l : ℝ) : Eigen37 l 0 := by
  have t : PDE37 l (fun _ => 0) := by
    intro x _
    refine ⟨contDiffAt_const,?_⟩
    have a (v : ℂ) : partial37 v (fun _ => 0) = (fun _ => 0) := by
      funext z
      simp [partial37]
    simp only [laplace37,a,add_zero,mul_zero]
  have a : coord37 0 Complex.re = (fun _ => 0) := by funext z;simp [coord37]
  have b : coord37 0 Complex.im = (fun _ => 0) := by funext z;simp [coord37]
  rw [Eigen37,a,b]
  exact ⟨t,t⟩

end Spec
end Estimate
end MX19
