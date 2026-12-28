import Trace35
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

def flipPair35 (sf : Squarefree n) (h : Bool) (k : ℕ) (F G : Field31) :=
  ∀ z, pull33 F (W33 sf.ne_zero z) = phase33 h k z * pull33 G z

theorem twice35 {sf : Squarefree n} (u : flipPair35 sf h k F G) :
    flipPair35 sf h k G F := by
  intro z
  have t := u (W33 sf.ne_zero z)
  rw [wtwice33,symphase33 sf] at t
  rw [t,← mul_assoc,unitphase33,one_mul]

theorem flipPet35 (a : Forms33 U phase33) {sf : Squarefree n}
    (f : F ∈ U n h k) (g : G ∈ U n h k) {A B : Field31}
    (u : flipPair35 sf h k F A) (v : flipPair35 sf h k G B) :
    pet32 (μ33 n) F G = pet32 (μ33 n) A B := by
  rw [μ33,Ω33,pet33,pet33,flip33 sf (a.st sf f g)]
  apply integral_congr_ae
  filter_upwards with z
  rw [dot33,dot33,u z,v z,star_mul]
  linear_combination pull33 A z * star (pull33 B z) * unitphase33 h k z

theorem flipDil35 {sf : Squarefree (m*(d*e))}
    (u : flipPair35 (left33 sf) h k F G) :
    flipPair35 sf h k (dilate31 d F) (dilate31 e G) := by
  have nz := right_ne_zero_of_mul sf.ne_zero
  have ed := right_ne_zero_of_mul nz
  have dd := left_ne_zero_of_mul nz
  intro z
  have t : (d:ℂ) * (W33 sf.ne_zero z:ℂ) =
      (W33 (left33 sf).ne_zero (zoom33 ed z):ℂ) := by
    rw [wcoe33,wcoe33,Nat.cast_mul,Nat.cast_mul]
    change (d:ℂ)*(-1 / _)= -1 / ((m:ℂ)*(e*z))
    field_simp
  rw [value33 d F t,u _,zoomval33 ed]
  change phase33 _ _ ((e:ℂ)*z) * _ = _
  rw [phase_mul33 ed]

theorem flipNew35 (a : Forms33 U phase33) (sf : Squarefree n)
    (g : New33 U n h k G) : ∃ B, New33 U n h k B ∧ flipPair35 sf h k G B := by
  obtain ⟨B,hB,w⟩ := a.fricke sf g.1
  refine ⟨B,⟨hB,?_⟩,w⟩
  intro m p eq hp b F f
  subst n
  obtain ⟨A,hA,v⟩ := a.fricke (left33 sf) f
  have t : flipPair35 sf h k (dilate31 (next33 b p) F) (dilate31 (next33 (!b) p) A) := by
    intro z
    cases b
    · change pull33 (dilate31 1 F) _ = _ * pull33 (dilate31 p A) _
      rw [dilone33,wscale34 sf v]
    change pull33 (dilate31 p F) _ = _ * pull33 (dilate31 1 A) _
    rw [scaleW33 sf,v,dilone33]
  rw [flipPet35 a (a.up sf hp f b) hB t (twice35 w)]
  exact g.2 _ _ rfl hp (!b) A hA

theorem newGo35 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (m*r*p))
    (g : New33 U (m*p) h k G) (hd : d ∣ r) (f : F ∈ U (m*r) h k) :
    pet32 (μ33 (m*r*p)) (dilate31 p F) (dilate31 d G) = 0 := by
  obtain ⟨e,rfl⟩ := hd
  have eq : m*p*(d*e) = m*(d*e)*p := by ring
  have t : Squarefree (m*p*(d*e)) := by rwa [eq]
  obtain ⟨B,hB,v⟩ := flipNew35 a (left33 t) g
  have w : flipPair35 sf h k (dilate31 d G) (dilate31 e B) := by
    have b := flipDil35 (sf:=t) v
    simpa only [eq] using b
  obtain ⟨A,hA,u⟩ := a.fricke (left33 sf) f
  have i : flipPair35 sf h k (dilate31 p F) A := by
    intro z
    rw [scaleW33 sf,u]
  have up := old33 a t g.1 d (dvd_mul_right _ _)
  rw [eq] at up
  rw [flipPet35 a (a.go sf Fact.out f) up i w]
  exact newStay35 a sf hB (dvd_mul_left _ _) hA

end Spec

end Estimate
end MX19
