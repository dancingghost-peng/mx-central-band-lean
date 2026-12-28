import Modes36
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

theorem empty36 {d : ℕ} (e : d = 0) (x : Vec34 d) : x = 0 := by
  subst d
  ext i
  exact Fin.elim0 i

namespace Modes36
variable {V : Resolution34 (atLevel33 R)} (D : Modes36 V)
include D
theorem orth (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n)
    (i : ℕ) (x : Vec34 (V.block n h i).d) (b : Bad35 n)
    (g : G ∈ atLevel33 R n h (V.block n h i).k)
    (t : pull33 G = transform36 sf h (V.block n h i).k b (pull33 ((V.block n h i).φ x)))
    (j : ℕ) (w : (V.block n h j).fits (V.block n h i).k) (ne : j ≠ i)
    (y : Vec34 (V.block n h j).d) :
    pet32 (μ33 n) ((V.block n h j).φ y) G = 0 := by
  by_cases hi : (V.block n h i).d = 0
  · rw [empty36 hi x,map_zero,show pull33 0 = 0 from rfl,map_zero] at t
    rw [μ33,Ω33,pet33]
    simp [dot33,t]
  by_cases hj : (V.block n h j).d = 0
  · rw [empty36 hj y,map_zero,μ33,Ω33,pet33]
    simp [dot33,pull33]
  cases h
  · obtain ⟨r,hr,hr',z⟩ := D.sep sf hj hi ne
    apply radialOrth36 a c sf (V.fitmem n false j _ w y) g (D.mean sf j y r hr hr') _ z
    rw [t]
    exact radialMove36 sf b r _ (D.mean sf i x r hr hr')
  exact (ne (D.hol sf hj hi (w rfl))).elim

theorem project (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n)
    (i : ℕ) (x : Vec34 (V.block n h i).d) (b : Bad35 n)
    (g : G ∈ atLevel33 R n h (V.block n h i).k)
    (t : pull33 G = transform36 sf h (V.block n h i).k b (pull33 ((V.block n h i).φ x))) :
    pull33 ((V.block n h i).φ ((V.block n h i).coeff G)) = pull33 G := by
  let P := V.block n h i
  let Y := P.φ (P.coeff G)
  have y : Y ∈ atLevel33 R n h P.k := P.mem _
  have e := submem34 g y
  have zz : pet32 (μ33 n) (G-Y) (G-Y) = 0 := by
    apply V.vanishes sf e
    intro j w u
    rw [subpair34 a sf g y (V.fitmem n h j _ w u)]
    by_cases ij : j=i
    · subst j
      exact sub_eq_zero.mpr ((P.dual _ g u).trans (P.iso _ u).symm)
    have d := V.orth sf (show P.fits P.k from fun _ => rfl) w (Ne.symm ij) (P.coeff G) u
    rw [← swap33 n G,D.orth a c sf i x b g t j w ij u,star_zero,d,sub_zero]
  exact (sub_eq_zero.mp (show pull33 G - pull33 Y = 0 from
    vanish36 (cusp33 a).forms sf e (c.cont _ e.1) zz)).symm
end Modes36

namespace Piece34
variable (P : Piece34 (atLevel33 R) n h)
def view36 : ↥P.K →ₗ[ℂ] (ℍ → ℂ) where
  toFun x := pull33 (P.φ x.val)
  map_add' := by intro x y;rw [Submodule.coe_add,map_add];rfl
  map_smul' := by intro r x;rw [Submodule.coe_smul,map_smul];rfl
theorem inj36 : Function.Injective P.view36 := by
  intro x y eq
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro z
  rw [← P.iso,← P.iso]
  exact petCongr34 _ _ (congrFun eq)
end Piece34

theorem Modes36.lift {V : Resolution34 (atLevel33 R)} (D : Modes36 V)
    (a : Regular33 R) (c : Reg36 R) (sf : Squarefree n) (h : Bool) (i : ℕ) (b : Bad35 n) :
    let P := (V.spectrum a).block n h i
    ∃ L : Module.End ℂ ↥P.K, ∀ x, P.view36 (L x) = transform36 sf h P.k b (P.view36 x) := by
  let P := (V.spectrum a).block n h i
  have s (x : P.K) : ∃ y : P.K, P.view36 y = transform36 sf h P.k b (P.view36 x) := by
    obtain ⟨A,v,r⟩ := transform36.fresh sf a c b (P.isNew (cusp33 a) sf x)
    exact ⟨⟨P.coeff A,P.projK v⟩,(D.project a c sf i x.val b v.1 r).trans r⟩
  choose L e using s
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ },e⟩
  · intro x y
    apply P.inj36
    rw [e,map_add,map_add,map_add,e,e]
  intro r x
  apply P.inj36
  rw [RingHom.id_apply,e,map_smul,map_smul,map_smul,e]

end Spec

end Estimate
end MX19
