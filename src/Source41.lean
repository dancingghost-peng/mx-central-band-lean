import FirstNe41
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
variable {T a b r s : ℝ} {z w : ℂ}
structure Source41 (n : ℕ) (h : Bool) (k : ℕ) (ν : ℝ) (F : Field31) (L : ℕ → ℝ) : Prop where
  fresh : New33 U39 n h k F
  valid : if h then 2 ≤ k ∧ Even k else -(7/64)^2 ≤ ν
  laplace : h = false → Eigen37 (1/4 + ν) (pull33 F)
  parity : h = false → ∃ o : Bool, ∀ u y, 0 < y →
    F (-u) y = (if o then -1 else 1) * F u y
  good : GoodEigen33 n F L
  bad : ∀ p [Fact p.Prime], p ∣ n → ∀ z,
    lowerSum35 p F z = ((Real.sqrt p*L p : ℝ):ℂ)*pull33 F z
  first : ∃ c : ℂ, c ≠ 0 ∧ ∀ t, 0 < t → scaled31 F 1 t = c*shape31 h k ν t
  recLaw : ∀ t, 0 < t → Rec35 n L (fun m => scaled31 F m t)

namespace Piece34.Extra35
variable {P : Piece34 U39 n h} {sf : Squarefree n} (D : P.Extra35 (cusp33 regular38) sf)

theorem badEv41 (b : D.Raw) (j : P.Num) (p : ℕ) [hp : Fact p.Prime] (v : p ∣ n) (z : ℍ) :
    lowerSum35 p (P.φ (D.pick.B j)) z =
      ((Real.sqrt p * tab36 D j p : ℝ):ℂ)*pull33 (P.φ (D.pick.B j)) z := by
  have nc : ¬ n.Coprime p := fun c => hp.out.coprime_iff_not_dvd.mp c.symm v
  have e := D.primeEv j hp.out
  rw [primeOp,dif_neg nc,scale,if_neg nc,one_mul] at e
  rw [← b.bad _ p v z,e,Submodule.coe_smul,map_smul,tab36,dif_pos hp.out,Complex.ofReal_mul,mul_assoc]
  rfl
end Piece34.Extra35

namespace Blocks37
variable {V : Resolution34 U39} (A : Blocks37 V)
theorem source41 (sf : Squarefree n) (h : Bool) (i : ℕ)
    (j : ((V.spectrum regular38).block n h i).Num) :
    let E := (A.modes reg38).ops regular38 reg38 sf h i
    Source41 n h (V.block n h i).k (V.block n h i).ν
      ((V.block n h i).φ (E.pick.B j).val) (Piece34.tab36 E j) := by
  intro E
  let P := (V.spectrum regular38).block n h i
  let b : E.Raw := (A.modes reg38).initial regular38 reg38 sf h i (A.first40 sf h i)
  let W := E.fromRaw b
  have nz : (V.block n h i).d ≠ 0 := by
    intro r
    exact E.pick.B.orthonormal.ne_zero j (Subtype.ext (empty36 r (E.pick.B j).val))
  refine ⟨P.isNew (cusp33 regular38) sf _,V.bounds sf nz,?_,fun mh =>
    ⟨E.odd j,E.sign j mh⟩,E.ev41 j,E.badEv41 b j,
    ⟨_,E.first_ne41 W j,W.shape _⟩,E.rawRec41 W j⟩
  intro mh
  subst h
  exact A.laplace sf i nz _
end Blocks37
end Spec
end Estimate
end MX19
