import Chart38
import Tri38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

def cusp38 : Ambient33 := fun h k =>
  { carrier := {f | ∀ a : G33, Chart38 h k (Slash33 h k a f)}
    zero_mem' := by
      intro a
      rw [show Slash33 h k a 0 = 0 by funext z;simp [Slash33]]
      exact Chart38.zero h k
    add_mem' := by
      intro f g u v a
      rw [show Slash33 h k a (f+g) = Slash33 h k a f + Slash33 h k a g by
        funext z;simp [Slash33,mul_add]]
      exact (u a).add (v a)
    smul_mem' := by
      intro c f u a
      rw [show Slash33 h k a (c • f) = c • Slash33 h k a f by
        funext z;simp only [Slash33,Pi.smul_apply,smul_eq_mul];ring]
      exact (u a).smul c }

theorem chart38 (u : f ∈ cusp38 h k) (a : G33) :
    Chart38 h k (Slash33 h k a f) := u a

theorem base38 (u : f ∈ cusp38 h k) : Chart38 h k f := by
  simpa only [oneSlash38] using chart38 u 1

theorem slash38 (u : f ∈ cusp38 h k) (a : G33) : Slash33 h k a f ∈ cusp38 h k := by
  intro b
  rw [← funext (slashprod33 h k a b f)]
  exact chart38 u _

theorem zoom38 (u : f ∈ cusp38 h k) (hd : d ≠ 0) : (fun z => f (zoom33 hd z)) ∈ cusp38 h k := by
  intro b
  let T := decompose38 hd b
  change Chart38 h k (Slash33 h k b (f ∘ zoom33 hd))
  rw [T.slash hd]
  exact (chart38 u _).affine _ _

theorem rev38 (u : f ∈ cusp38 h k) : f ∘ mirror36 h ∈ cusp38 h k := by
  cases h with
  | true => exact u
  | false =>
    intro b
    have e : Slash33 false k b (f ∘ mirror36 false) =
        Slash33 false k (opposite36 b) f ∘ rev36 := by
      funext z
      have p (t : ℂ) : phase33 false k t = 1 := by simp [phase33]
      simp only [Slash33,Function.comp_apply,p,mirror36,Bool.false_eq_true,if_false,opp36]
    rw [e]
    exact (chart38 u _).reflect

theorem regular38 : Regular33 cusp38 where
  translate u a := slash38 u a
  scale u _ hd := zoom38 u hd
  lp sf _ _ _ v auto := square38 sf auto (base38 v).cont (fun a => (chart38 v a).fall)

theorem reg38 : Reg36 cusp38 where
  cont _ v := (base38 v).cont
  mirror v := rev38 v

end Spec
end Estimate
end MX19
