import End41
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
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
variable {l r : ℝ}

theorem partialScale42 {v : ℂ → ℝ} {w : ℂ} (d : DifferentiableAt ℝ v (r • w)) (z : ℂ) :
    partial37 z (fun u => v (r • u)) w = r * partial37 z v (r • w) := by
  let L := r • ContinuousLinearMap.id ℝ ℂ
  have a := d.hasFDerivAt.comp w (L.hasFDerivAt)
  change fderiv ℝ (v ∘ L) w z = _
  erw [a.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ v (r • w) (r • z) = _
  rw [map_smul];rfl

theorem PDE37.scale42 {v : ℂ → ℝ} (u : PDE37 l v) (p : 0 < r) :
    PDE37 l (fun w => v (r • w)) := by
  intro w hw
  have hi {t : ℂ} (h : H37 t) : H37 (r • t) := by
    simpa [H37] using mul_pos p (show 0 < t.im from h)
  have a := (u (r • w) (hi hw)).1
  refine ⟨a.comp w (g:=v) (f:=fun z : ℂ => r • z) (by fun_prop),?_⟩
  have e (z : ℂ) : partial37 z (partial37 z (fun t => v (r • t))) w =
      r^2 * partial37 z (partial37 z v) (r • w) := by
    have b : partial37 z (fun t => v (r • t)) =ᶠ[𝓝 w] fun t => r * partial37 z v (r • t) := by
      filter_upwards [H37near hw] with t ht
      exact partialScale42 ((u _ (hi ht)).1.differentiableAt (by norm_num)) z
    have d := (show ContDiffAt ℝ 1 (partial37 z v) (r • w) from
      (a.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
    have ds : DifferentiableAt ℝ (fun t => partial37 z v (r • t)) w :=
      d.comp w (f:=fun z : ℂ => r • z) (by fun_prop)
    have k := (ds.hasFDerivAt.const_mul r).fderiv
    rw [partial37,b.fderiv_eq (𝕜:=ℝ),k]
    change r * partial37 z (fun t => partial37 z v (r • t)) w = _
    rw [partialScale42 d,sq,mul_assoc]
  rw [laplace37,e,e,← (u _ (hi hw)).2,laplace37,Complex.smul_im,smul_eq_mul]
  ring

theorem Eigen37.dilate42 (u : Eigen37 l (pull33 F)) (p : 0 < n) :
    Eigen37 l (pull33 (dilate31 n F)) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast p
  have e (r : ℂ → ℝ) : coord37 (pull33 (dilate31 n F)) r =
      fun w => coord37 (pull33 F) r ((n:ℝ) • w) := by
    funext w
    by_cases v : 0 < w.im
    · simp [coord37,pull33,dilate31,v,mul_pos pos v]
    simp [coord37,v,not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos pos.le (not_lt.mp v))]
  rw [Eigen37,e,e]
  exact ⟨u.1.scale42 pos,u.2.scale42 pos⟩
end Spec
end Estimate
end MX19
