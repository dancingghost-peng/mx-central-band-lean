import Start36
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

namespace Piece34
variable {P : Piece34 (atLevel33 R) n h} {sf : Squarefree n}
    {L : Bad35 n → Module.End ℂ ↥P.K}
    (a : Regular33 R) (d : ∀ j, P.Implements36 sf j (L j))

theorem signed36 (j : P.Num) (hp : p.Prime) (v : p ∣ n) :
    |(extra36 a d).primeValue j p hp| = (Real.sqrt p)⁻¹ := by
  let E := extra36 a d
  let i : Bad35 n := some ⟨p,hp,v⟩
  let x := E.pick.B j
  let l := E.pick.L j (.inr i)
  let w := weight36 i
  have e : (w:ℂ) • L i x = (l:ℂ) • x := E.pick.ev j (.inr i)
  have r : ((w:ℂ) * w) • x = ((l:ℂ) * l) • x := by
    calc
      _ = (w:ℂ) • L i ((w:ℂ) • L i x) := by rw [map_smul,(d i).inv,smul_smul]
      _ = (w:ℂ) • L i ((l:ℂ) • x) := by rw [e]
      _ = (l:ℂ) • ((w:ℂ) • L i x) := by rw [map_smul,smul_comm]
      _ = _ := by rw [e,smul_smul]
  have t := smul_left_injective ℂ (E.pick.B.orthonormal.ne_zero j) r
  have b : w*w = l*l := by exact_mod_cast t
  have z : |l| = |w| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs,sq,sq,b]
  have u : ¬ n.Coprime p := fun c => hp.coprime_iff_not_dvd.mp c.symm v
  rw [Extra35.primeValue,dif_neg u]
  change |l| = _
  rw [z]
  change |-(Real.sqrt p)⁻¹| = _
  rw [abs_neg,abs_of_nonneg (by positivity)]
end Piece34

end Spec

end Estimate
end MX19
