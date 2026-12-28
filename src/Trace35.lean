import Coset35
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

def tr35 (m p : ℕ) [Fact p.Prime] (h : Bool) (k : ℕ) (G : Field31) (z : ℍ) :=
  ∑ i, Slash33 h k (gammaRep33 m p i) (pull33 G) z

theorem traceUp35 [Fact p.Prime] (sf : Squarefree (m*r*p)) (hd : d ∣ r)
    (nz : d ≠ 0) (u : Autom33 (m*p) h k (pull33 G)) (z : ℍ) :
    tr35 (m*r) p h k (dilate31 d G) z = tr35 m p h k G (zoom33 nz z) := by
  obtain ⟨σ,w⟩ := liftCosets35 sf hd nz
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  obtain ⟨g,hg,t⟩ := w i
  have e := autoi33.mp u _ hg
  have a : Slash33 h k g (pull33 G) (zoom33 nz z) =
      Slash33 h k (gammaRep33 m p (σ i)) (pull33 G) (zoom33 nz z) := by
    rw [show g = g * (gammaRep33 m p (σ i))⁻¹ * gammaRep33 m p (σ i) by group,
      slashprod33,e]
  rw [← a,Slash33,Slash33,← (t z).1,← (t z).2,zoomval33 nz]

theorem tracePair35 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (g : G ∈ U (n*p) h k) {H : Field31} (eH : ∀ z, pull33 H z = tr35 n p h k G z)
    (f : F ∈ U n h k) : pet32 (μ33 (n*p)) F G = pet32 (μ33 n) F H := by
  have up := a.stay sf (Fact.out (p:=p.Prime)) f
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33,unfold33 sf (a.st sf up g) (a.int sf up g)]
  apply integral_congr_ae
  filter_upwards with z
  rw [dot33,eH,tr35,star_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dot33,Slash33,a.auto (left33 sf) f _ (rep_mem33 n p i),star_mul,star_star]
  ring

theorem nullUp35 (a : Forms33 U phase33) (sf : Squarefree (m*r))
    (g : G ∈ U m h k) (zero : pet32 (μ33 m) G G = 0) :
    ∀ d, d ∣ r → pet32 (μ33 (m*r)) (dilate31 d G) (dilate31 d G) = 0 := by
  refine fullind33 (q:=m) (P:=fun s => ∀ d, d ∣ s →
    pet32 (μ33 (m*s)) (dilate31 d G) (dilate31 d G) = 0) ?_ ?_ sf
  · intro _ d hd
    rwa [Nat.eq_one_of_dvd_one hd,dilone33,mul_one]
  intro s p t hp ih d hd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,e,he,rfl⟩ := divstep33 hp hd
  have v := old33 a (left33 t) g e he
  rw [← mul_assoc,← dildil33]
  cases b
  · rw [show next33 false p = 1 by rfl,dilone33,fixed33 a t v v,ih e he,mul_zero]
  rw [show next33 true p = p by rfl,shift33 a t v v,ih e he,mul_zero]

theorem newStay35 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (m*r*p))
    (g : New33 U (m*p) h k G) (hd : d ∣ r) (f : F ∈ U (m*r) h k) :
    pet32 (μ33 (m*r*p)) F (dilate31 d G) = 0 := by
  have eq : m*p*r = m*r*p := by ring
  have t : Squarefree (m*p*r) := by rwa [eq]
  have u := old33 a t g.1 d hd
  rw [eq] at u
  obtain ⟨H,hH,eH⟩ := a.trace (left33 t) g.1
  have zero := g.2 m p rfl Fact.out false H hH
  rw [show next33 false p = 1 by rfl,dilone33,tracePair35 a (left33 t) g.1 eH hH] at zero
  have nz := ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul (left33 sf).ne_zero) hd
  have w (z : ℍ) : pull33 (dilate31 d H) z = tr35 (m*r) p h k (dilate31 d G) z := by
    rw [traceUp35 sf hd nz (a.auto (left33 t) g.1),zoomval33 nz]
    exact eH _
  rw [tracePair35 a sf u w f]
  exact nullpair33 a (left33 sf) (old33 a (left33 sf) hH d hd)
    (nullUp35 a (left33 sf) hH zero d hd) F f

end Spec

end Estimate
end MX19
