import Trace96
import Column96
import Pole96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90


/-- One physical family across all the quantifiers including the sieve loss. -/
theorem common (t : MX95.Fourth) (D : DeligneStatement) (K : Satake)
    (f : BK14) (g : BK19) (j : CompactBessel) (u : DrReal) :
    ∃ s : Seeds32, Ready42 s ∧
      (∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N → ∀ h, Dr42 (fixedCols42 s N h) C α) ∧
      (∀ N, Squarefree N → Forward s N) ∧
      (∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 → Reverse s N sg) := by
  obtain ⟨s,d⟩ := build t D K
  obtain ⟨C,c⟩ := dr u d (show 0 < MX19.Estimate.allowance 1 by unfold MX19.Estimate.allowance;norm_num)
  have q (N) (v : Squarefree N) (h) :=
    (fixedCols42 s N h).sieve v (c N v h)
  exact ⟨s,d,fun _ h => dr u d h,fun N v => pos f d v (q N v false),
    fun N v _ e => neg g j d v e (q N v)⟩

theorem articles (t : MX95.Fourth) (D : DeligneStatement) (K : Satake)
    (f : BK14) (g : BK19) (j : CompactBessel) (u : DrReal)
    (w : Weil42) (l : Tail) : Articles := by
  obtain ⟨s,d,c,p,r⟩ := common t D K f g j u
  refine ⟨?_,fun N v => ⟨s,d,p N v⟩,fun N v sg e => ⟨s,d,r N v sg e⟩,w,pole l⟩
  intro α a
  obtain ⟨C,b⟩ := c α a
  exact ⟨C,fun N v h => ⟨s,d,fixedCols42 s N h,b N v h⟩⟩
end MX96
