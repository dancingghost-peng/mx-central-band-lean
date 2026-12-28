import Op36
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

def weight36 : Bad35 n → ℝ
  | none => 1
  | some p => -(Real.sqrt p.val)⁻¹

namespace Piece34
variable {P : Piece34 (atLevel33 R) n h} {sf : Squarefree n}
    {L : Bad35 n → Module.End ℂ ↥P.K}
    (a : Regular33 R) (d : ∀ j, P.Implements36 sf j (L j))

def extra36 : P.Extra35 (cusp33 a) sf where
  A j := (weight36 j : ℂ) • L j
  symm j := by
    intro x y
    refine (inner_smul_left (L j x) y (weight36 j:ℂ)).trans (Eq.trans ?_
      (inner_smul_right x (L j y) (weight36 j:ℂ)).symm)
    rw [(d j).symm a];simp
  commute := by
    intro i j _
    apply LinearMap.ext
    intro x
    change (weight36 i:ℂ) • L i ((weight36 j:ℂ) • L j x) =
      (weight36 j:ℂ) • L j ((weight36 i:ℂ) • L i x)
    have e : L i (L j x) = L j (L i x) := DFunLike.congr_fun ((d i).commute (d j)) x
    rw [map_smul,map_smul,e,smul_comm]
  mix i j := by
    apply LinearMap.ext
    intro x
    change P.good35 (cusp33 a) sf i ((weight36 j:ℂ) • L j x) =
      (weight36 j:ℂ) • L j (P.good35 (cusp33 a) sf i x)
    rw [map_smul]
    exact congrArg (fun y : P.K => (weight36 j:ℂ) • y) (DFunLike.congr_fun ((d j).mix a i) x)
  square x := by
    simp only [weight36,Complex.ofReal_one,one_smul]
    exact (d none).inv x
  parity := by
    intro e x u y hy
    subst h
    simp only [weight36,Complex.ofReal_one,one_smul]
    let z : ℍ := ⟨⟨u,y⟩,hy⟩
    have r : rev36 z = ⟨⟨-u,y⟩,hy⟩ := by
      apply UpperHalfPlane.ext
      rw [revval36]
      apply Complex.ext <;> simp [z]
    have t : P.view36 (L none x) z = P.view36 x (rev36 z) := congrFun (d none x) z
    rw [r] at t
    exact t

theorem atBad36 (c : Reg36 R) (x : P.K) (p : ℕ) [hp : Fact p.Prime] (v : p ∣ n) (z : ℍ) :
    (Real.sqrt p:ℂ) * pull33 (P.φ ((extra36 a d).A (some ⟨p,hp.out,v⟩) x)) z =
      lowerSum35 p (P.φ x) z := by
  let j : Prime36 n := ⟨p,hp.out,v⟩
  have u : AL36 n p (rep36 sf j) := repSpec36 sf j
  have w : P.view36 (L (some j) x) = act36 hp.out.ne_zero (rep36 sf j) h P.k (pull33 (P.φ x)) :=
    d (some j) x
  have q : (Real.sqrt p:ℂ) ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)).ne'
  rw [u.bad a sf c.cont (P.isNew (cusp33 a) sf x) z]
  change (Real.sqrt p:ℂ) * P.view36 (((-(Real.sqrt p)⁻¹:ℝ):ℂ) • (L (some j) x)) z = _
  rw [map_smul,w,Pi.smul_apply,smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_inv]
  field_simp
end Piece34

end Spec

end Estimate
end MX19
