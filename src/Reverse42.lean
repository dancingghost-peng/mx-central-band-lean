import Classics42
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
def reverseTerm42 (s : Seeds32) (H : ℝ → ℂ) (x y : ℕ) (v : Roster42 s N sg) :=
  let g := (s.basis32 N v.val.1).modes
  let k := v.val.2
  transformD H sg v.val.1 (g.k k) (g.ν k) (if g.odd k then -1 else 1) 0 *
    (g.rho k x * star (g.rho k y))

theorem back42 (B : Base32 s) (sf : Squarefree N) (hs : sg=1 ∨ sg= -1)
    (b : ∀ h, Columns42 (s.basis32 N h)) (W : Lines42 N) (K : BK319_42 s N sg b W) :
    reverseTest32 s N sg := by
  rintro H ⟨p,t⟩ x y hx hy
  obtain ⟨Z,z⟩ := B.zeta
  obtain ⟨w,hw,e⟩ := K H (compact42 p t) x y hx hy
  let f := fun v : Roster42 s N sg => reverseTerm42 s H x y v
  have a : Summable (fun v => ‖f v‖) :=
    B.originals.sources.inverse_abs32 sf hs p t hx hy 0
  have d : (∑' v : Roster42 s N sg, mell42 H (kernel42 (s.basis32 N v.val.1) sg v.val.2) *
       discrete42 (b v.val.1) sg x y v.val.2) = ∑' v, f v := by
    apply tsum_congr
    intro v
    exact inverse_eq42 (b v.val.1) v.property.1 v.property.2 hx hy H
  rw [d,reverse_line42 sf] at e
  exact limit42 a (inv_line32 z hs p t hx hy 0) (e.trans hw.eval.symm)
end Spec
end Estimate
end MX19
