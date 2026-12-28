import Layer92
import Unit92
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

variable {l : ℝ} {a : ℍ → ℝ}

theorem scale_pde {f : ℂ → ℝ} (h : PDE37 l f) (C : ℝ) : PDE37 l (C • f) := by
  have j (v : ℂ) (g : ℂ → ℝ) : partial37 v (C • g) = C • partial37 v g := by
    funext x
    simp [partial37,fderiv_const_smul_field]
  intro x hx
  refine ⟨contDiffAt_const.smul (h _ hx).1,?_⟩
  have b := (h x hx).2
  unfold laplace37 at *
  simp only [j,Pi.smul_apply,smul_eq_mul]
  linear_combination C * b

theorem pde0 (l : ℝ) : PDE37 l (fun _ => 0) := by
  have j (v : ℂ) : partial37 v (fun _ => 0) = fun _ => 0 := by
    funext x; simp [partial37]
  intro x _
  exact ⟨contDiffAt_const,by simp [laplace37,j]⟩

theorem fixed {f : ℂ → ℝ} {z : ℍ} (h : PDE37 l f) (e : f z≠0) :
    ∃ (b : Bump) (C : ℝ), C≠0 ∧ ∀ g : ℂ → ℝ, PDE37 l g →
      ∀ w : ℍ, act b (onH37 g) w = C * onH37 g w := by
  obtain ⟨d,hd,t⟩ := scalar h e
  have u : onH37 f z ≠ 0 := e
  have i := (normalized h.classical.cont z).eventually (eventually_ne_nhds u)
  obtain ⟨j,hj,a⟩ := ((shrinks.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hd)).and i).exists
  have v : S (bump j) (onH37 f) z ≠ 0 := fun q => a (by
    change S (bump j) (onH37 f) z / massB (bump j) = 0
    rw [q,zero_div])
  exact ⟨bump j,_,div_ne_zero v e,t _ hj⟩
end MX92
