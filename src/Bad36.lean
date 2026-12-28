import Old36
import Trace36
import Zero36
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

theorem AL36.bad (u : AL36 n p g) (a : Regular33 R) (sf : Squarefree n)
    [Fact p.Prime] (co : ∀ f ∈ R h k, Continuous f)
    (v : New33 (atLevel33 R) n h k F) (z : ℍ) :
    lowerSum35 p F z = -act36 u.nz g h k (pull33 F) z := by
  obtain ⟨m,e⟩ := u.dvd
  rw [mul_comm] at e
  subst n
  obtain ⟨A,w,t⟩ := u.fresh a sf Fact.out v
  have r : pull33 F = act36 u.nz g h k (pull33 A) := by rw [t,u.twice v.1.2]
  have e := traceZero36 a sf w co z
  rw [alTrace36 sf u w.1.2 r,t,add_comm] at e
  exact eq_neg_of_add_eq_zero_left e

end Spec

end Estimate
end MX19
