import Law36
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

def Good36 {a₀ : Cusp33 (atLevel33 R)} (E : P.Extra35 a₀ sf) : Prop :=
  ∀ j (p : ℕ) (hp : p.Prime), ¬ p ∣ n → ∃ x y : ℂ,
    x+y = E.primeValue j p hp ∧ x*y = 1 ∧
    ‖x‖ ≤ (p:ℝ)^theta31 h ∧ ‖y‖ ≤ (p:ℝ)^theta31 h

def tab36 {a₀ : Cusp33 (atLevel33 R)} (E : P.Extra35 a₀ sf) (j : P.Num) (p : ℕ) :=
  if t : p.Prime then E.primeValue j p t else 0

theorem localRoot36 (H : Good36 (extra36 a d)) (j : P.Num) (p : ℕ) :
    ∃ x y : ℂ, (p ∣ n → y = 0) ∧ (p.Prime →
      x+y = tab36 (extra36 a d) j p ∧ x*y = (if p ∣ n then 0 else 1) ∧
      ‖x‖ ≤ (p:ℝ)^theta31 h ∧ ‖y‖ ≤ (p:ℝ)^theta31 h) := by
  by_cases hp : p.Prime
  · rw [tab36,dif_pos hp]
    by_cases v : p ∣ n
    · have o : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
      have z := Real.one_le_rpow o (show 0 ≤ theta31 h by unfold theta31;split <;> norm_num)
      have e : (Real.sqrt p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr o)
      refine ⟨(extra36 a d).primeValue j p hp,0,fun _ => rfl,fun _ => ?_⟩
      rw [if_pos v,add_zero,mul_zero,Complex.norm_real,Real.norm_eq_abs,signed36 a d j hp v,norm_zero]
      exact ⟨rfl,rfl,e.trans z,zero_le_one.trans z⟩
    obtain ⟨x,y,t⟩ := H j p hp v
    exact ⟨x,y,fun e => (v e).elim,fun _ => by rw [if_neg v];exact t⟩
  exact ⟨0,0,fun _ => rfl,fun e => (hp e).elim⟩

def roots36 (H : Good36 (extra36 a d)) (j : P.Num) :
    Local36 n h (tab36 (extra36 a d) j) where
  x p := (localRoot36 a d H j p).choose
  y p := (localRoot36 a d H j p).choose_spec.choose
  sum p hp := ((localRoot36 a d H j p).choose_spec.choose_spec.2 hp).1
  mul p hp := ((localRoot36 a d H j p).choose_spec.choose_spec.2 hp).2.1
  bound p hp := ((localRoot36 a d H j p).choose_spec.choose_spec.2 hp).2.2

theorem badRoot36 (H : Good36 (extra36 a d)) (j : P.Num) (v : p ∣ n) :
    (roots36 a d H j).y p = 0 := (localRoot36 a d H j p).choose_spec.choose_spec.1 v

def scalars36 (H : Good36 (extra36 a d)) : (extra36 a d).Scalars where
  L j := (roots36 a d H j).value
  prime j p hp := by rw [(roots36 a d H j).prime hp,tab36,dif_pos hp]
  euler j := (roots36 a d H j).euler
  law j := (roots36 a d H j).law
end Piece34

end Spec

end Estimate
end MX19
