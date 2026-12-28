import Domain36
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

def trans36 (j : ℕ) : G33 := ⟨!![1,(j:ℤ);0,1],by simp [Matrix.det_fin_two]⟩

theorem atLower36 [Fact p.Prime] (hp : p ≠ 0) (j : ZMod p) (z : ℍ) :
    zoom33 hp (lower33 p j z) = trans36 j.val • z := by
  apply UpperHalfPlane.ext
  change (p:ℂ)*(((z:ℂ)+j.val)/p) = _
  rw [sl33]
  simp [hd33,trans36]
  field_simp [show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp]

theorem AL36.standard (sf : Squarefree (m*p)) :
    ∃ b, AL36 (m*p) p b ∧ b 1 0 = (m:ℤ) ∧ b 1 1 = (p:ℤ) := by
  obtain ⟨x,y,e⟩ := (Nat.coprime_of_squarefree_mul sf).symm.isCoprime
  let b : G33 := ⟨!![x,-y;(m:ℤ),(p:ℤ)],by
    rw [Matrix.det_fin_two]
    change x*(p:ℤ) - -y*m = 1
    linear_combination e⟩
  refine ⟨b,⟨right_ne_zero_of_mul sf.ne_zero,dvd_mul_left _ _,?_,dvd_refl _⟩,rfl,rfl⟩
  rw [Nat.cast_mul,mul_comm];exact dvd_refl _

theorem representative36 [Fact p.Prime] (cp : Nat.Coprime m p)
    (t : b 1 0 = (m:ℤ)) (s : b 1 1 = (p:ℤ)) (i : ZMod p) :
    (b*trans36 (perm33 m p i).val)*(gammaRep33 m p (some i))⁻¹ ∈ Gamma0 (m*p) := by
  obtain ⟨x,hx⟩ := decomp33 cp i
  rw [gamma33,bottom33,mulEntry36,mulEntry36,t,s]
  refine ⟨x-1,?_⟩
  change ((m:ℤ)*1+p*0)*(m*(i.val:ℤ)+1) -
      ((m:ℤ)*(perm33 m p i).val + p*1)*m = _
  rw [Nat.cast_mul]
  linear_combination (m:ℤ) * hx

theorem alTrace36 [Fact p.Prime] (sf : Squarefree (m*p)) (u : AL36 (m*p) p g)
    (a : Autom33 (m*p) h k (pull33 F)) {H : Field31}
    (e : pull33 H = act36 u.nz g h k (pull33 F)) (z : ℍ) :
    tr35 m p h k F z = pull33 F z + lowerSum35 p H z := by
  obtain ⟨b,v,t,s⟩ := AL36.standard sf
  rw [tr35,Fintype.sum_option,lowerSum35]
  congr 1
  · change Slash33 h k 1 (pull33 F) z = _
    exact congrFun (autoi33.mp a 1 (Gamma0 _).one_mem) z
  refine Fintype.sum_equiv (perm33 m p) _ _ ?_
  intro i
  rw [e,agree36 u v a,act36,atLower36]
  let j := (perm33 m p i).val
  let c := gammaRep33 m p (some i)
  have w := autoi33.mp a _ (representative36 (Nat.coprime_of_squarefree_mul sf) t s i)
  have r : Slash33 h k (b * trans36 j) (pull33 F) z = Slash33 h k c (pull33 F) z := by
    rw [show b*trans36 j = b*trans36 j*c⁻¹*c by group,slashprod33]
    exact congrArg (fun f => Slash33 h k c f z) w
  rw [slashprod33,Slash33] at r
  have d : hd33 (trans36 j) z = 1 := by simp [hd33,trans36]
  rw [d,show phase33 h k 1 = 1 by simp [phase33],star_one,one_mul] at r
  exact r.symm

end Spec

end Estimate
end MX19
