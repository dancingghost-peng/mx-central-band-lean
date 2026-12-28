import Block36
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
    {i j : Bad35 n} {L M : Module.End ℂ ↥P.K}
def Implements36 (P : Piece34 (atLevel33 R) n h) (sf : Squarefree n) (j : Bad35 n) (L : Module.End ℂ ↥P.K) : Prop :=
  ∀ x, P.view36 (L x) = transform36 sf h P.k j (P.view36 x)

namespace Implements36
variable (d : P.Implements36 sf j L)
include d

theorem inv (x : P.K) : L (L x) = x := by
  apply P.inj36
  rw [d _,d _]
  exact transform36.twice sf j (P.mem _).2

theorem pair (a : Regular33 R) (x y : P.K) : ⟪L x,L y⟫ = ⟪x,y⟫ := by
  change ⟪(L x).val,(L y).val⟫ = ⟪x.val,y.val⟫
  rw [← P.iso,← P.iso]
  exact (transform36.iso sf a j (P.mem y) (P.mem x) (d y) (d x)).symm

theorem symm (a : Regular33 R) : Sym35 (E:=↥P.K) L := by
  intro x y
  have e := d.pair a x (L y)
  rwa [d.inv] at e

theorem commute (e : P.Implements36 sf i M) : Commute L M := by
  apply LinearMap.ext
  intro x
  change L (M x) = M (L x)
  apply P.inj36
  rw [d _,e _,e _,d _]
  exact transform36.commute sf j i (P.mem _).2

theorem prime (a : Regular33 R) (hp : p.Prime) (cp : n.Coprime p) :
    Commute (P.good35 (cusp33 a) sf (some ⟨p,hp,cp⟩)) L := by
  let _ : Fact p.Prime := ⟨hp⟩
  let T := P.good35 (cusp33 a) sf (some ⟨p,hp,cp⟩)
  have e (x y : P.K) : ⟪y,T x⟫ = ⟪L y,T (L x)⟫ := by
    have b := transform36.raised (A:=P.φ (L x)) (B:=P.φ (L y)) sf a j hp cp (P.mem x) (P.mem y) (d x) (d y)
    rw [P.hpair (cusp33 a) sf cp,P.hpair (cusp33 a) sf cp] at b
    exact b
  apply LinearMap.ext
  intro x
  change T (L x) = L (T x)
  apply ext_inner_left ℂ
  intro y
  have b := e x (L y)
  rw [d.inv] at b
  rw [← b,d.symm a y (T x)]
end Implements36

theorem fricke36 (a : Regular33 R) (sf : Squarefree n) (x : P.K) :
    P.view36 (P.good35 (cusp33 a) sf none x) =
      act36 sf.ne_zero ModularGroup.S h P.k (P.view36 x) := by
  funext z
  have b : ModularGroup.S • zoom33 sf.ne_zero z = W33 sf.ne_zero z := by
    apply UpperHalfPlane.ext
    rw [sl33,wcoe33]
    simp [hd33,ModularGroup.S,zoom33]
  have e : hd33 ModularGroup.S (zoom33 sf.ne_zero z) = (n:ℂ)*z := by
    simp [hd33,ModularGroup.S,zoom33]
  change pull33 (P.φ (P.T none x)) z = act36 _ _ _ _ (pull33 (P.φ x)) z
  rw [act36,Slash33,b,e,phase_mul33 sf.ne_zero,P.fricke sf.ne_zero,← mul_assoc,
    mul_comm (star _),unitphase33,one_mul]

theorem Implements36.mix (d : P.Implements36 sf j L) (a : Regular33 R) (r : Op34 n) :
    Commute (P.good35 (cusp33 a) sf r) L := by
  rcases r with _|⟨p,hp,cp⟩
  · apply LinearMap.ext
    intro x
    change P.good35 (cusp33 a) sf none (L x) = L (P.good35 (cusp33 a) sf none x)
    apply P.inj36
    rw [fricke36 a sf,d _,d _,fricke36 a sf]
    exact (transform36.total sf j (P.mem _).2).symm
  exact d.prime a hp cp
end Piece34

end Spec

end Estimate
end MX19
