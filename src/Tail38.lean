import Cover38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

def tail38 (f : ℍ → ℂ) := ∃ C T : ℝ, ∀ z : ℍ, T ≤ z.im → ‖f z‖*z.im ≤ C

theorem fdBound38 (c : Continuous f) (u : tail38 f) :
    ∃ C : ℝ, ∀ z ∈ 𝒟, ‖f z‖ ≤ C := by
  obtain ⟨A,T,p⟩ := u
  obtain ⟨B,b⟩ := (isCompact_truncatedFundamentalDomain T).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max (2*A) B, fun z hz => ?_⟩
  rcases le_total T z.im with hy|hy
  · apply le_max_of_le_left
    nlinarith [p z hy,mul_le_mul_of_nonneg_left (high38 hz).le (norm_nonneg (f z))]
  exact le_max_of_le_right (b _ ⟨hz,hy⟩)

theorem fromTail38 (sf : Squarefree n) (u : Autom33 n h k f)
    (v : ∀ a, Continuous (Slash33 h k a f) ∧ tail38 (Slash33 h k a f)) :
    ∀ a, Fall38 (Slash33 h k a f) := by
  obtain ⟨t,fin,w⟩ := reps38 sf
  choose C b using fun a => fdBound38 (v a).1 (v a).2
  obtain ⟨M,hM⟩ := (fin.image C).bddAbove
  have bound (z : ℍ) : ‖f z‖ ≤ M := by
    obtain ⟨a,q⟩ := exists_smul_mem_fd z
    obtain ⟨r,hr,e⟩ := w a⁻¹
    have m := (b r _ q).trans (hM (mem_image_of_mem C hr))
    rwa [← translateEq38 u e,normSlash38,inv_smul_smul] at m
  intro a
  obtain ⟨A,T,p⟩ := (v a).2
  refine ⟨max A (M*T), fun z => ?_⟩
  rcases le_total T z.im with hy|hy
  · exact le_max_of_le_left (p _ hy)
  apply le_max_of_le_right
  rw [normSlash38]
  have t := bound (a • z)
  exact mul_le_mul t hy z.im_pos.le ((norm_nonneg _).trans t)

end Spec
end Estimate
end MX19
