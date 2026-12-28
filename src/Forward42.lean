import Transport42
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
open MX18 MX
namespace References42
variable (R : References42) (A : Ready42 s)

include R A in
theorem dr42 (α : ℝ) (v : 0 < α) :
    ∃ C : ℝ, ∀ N, Squarefree N → ∀ h, (s.basis32 N h).modes.D47 C α := by
  obtain ⟨C,u⟩ := (R.onTable A).sieve α v
  refine ⟨C,fun N sf h => ?_⟩
  exact (fixedCols42 s N h).sieve sf (u N sf h)

include R A in
theorem pos42 (N : ℕ) (sf : Squarefree N) :
    (s.basis32 N false).modes.Direct32 := by
  let B := s.basis32 N false
  obtain ⟨Z,z⟩ := zeta_transfer42 R.zeta
  obtain ⟨C,d⟩ := R.dr42 A (allowance 1) (by unfold allowance;norm_num)
  have K := (R.onTable A).positive N sf
  intro h hh x y hx hy
  obtain ⟨w,hw,e⟩ := K h (strip42 hh) x y hx hy
  apply limit42 (B.modes.forward_abs32 (d N sf false) hh hx hy) (pos_line32 z hh hx hy)
  have f := hw.eval
  rw [positiveJ_eq42,geometry42] at f
  rw [direct_line42 sf] at e
  simp_rw [forward_eq42 (fixedCols42 s N false) h hx hy] at e
  rw [f]
  exact e

include R A in
theorem base42 : Base32 s where
  dr := R.dr42 A
  pos := R.pos42 A
  weil := weil_transfer42 R.weil
  zeta := zeta_transfer42 R.zeta
end References42
end Spec
end Estimate
end MX19
