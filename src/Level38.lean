import Space38
import Tail38
import Weight38
import Mean38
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

/- An independent, fixed-level test, using horizontal periods, high cusp
   tails and a single holomorphic function in the holomorphic case. -/
structure AtCusps38 (n : ℕ) (h : Bool) (k : ℕ) (f : ℍ → ℂ) : Prop where
  auto : Autom33 n h k f
  cont : Continuous f
  tail : ∀ a, tail38 (Slash33 h k a f)
  vanish : ∀ a {y : ℝ} (hy : 0 < y),
    (∫ x in (0:ℝ)..(n:ℝ), line38 (Slash33 h k a f) hy x) = 0
  hol : h = true → Hol38 k f
  weight : h = true → ¬(2 ≤ k ∧ Even k) → ∀ z, f z = 0

theorem chartMean38 (u : f ∈ cusp38 h k) (a : G33) {y T : ℝ} (hy : 0 < y)
    (p : Function.Periodic (line38 (Slash33 h k a f) hy) T) (s : ℝ) :
    (∫ x in s..s+T, line38 (Slash33 h k a f) hy x) = 0 :=
  noMode38 (lineCont38 (chart38 u a).cont hy) p ((chart38 u a).osc hy) _

theorem atCusps38 (u : f ∈ cusp38 h k) (v : Autom33 n h k f) : AtCusps38 n h k f where
  auto := v
  cont := (base38 u).cont
  tail a := by
    obtain ⟨C,r⟩ := (chart38 u a).fall
    exact ⟨C,1,fun z _ => r z⟩
  vanish a _ hy := by
    simpa only [zero_add] using chartMean38 u a hy (atCusp38 v a hy) 0
  hol := (base38 u).hol
  weight := (base38 u).weight

theorem AtCusps38.mem (v : AtCusps38 n h k f) (sf : Squarefree n) :
    f ∈ cusp38 h k := by
  intro a
  have c := contSlash38 v.cont h k
  have w (e : h = true) (t : ¬(2 ≤ k ∧ Even k)) :
      Slash33 h k a f = 0 := by
    funext z
    rw [Slash33,v.weight e t,mul_zero,Pi.zero_apply]
  refine ⟨c a,fromTail38 sf v.auto (fun r => ⟨c r,v.tail r⟩) a,?_,?_,
    fun e t z => congrFun (w e t) z⟩
  · intro y hy
    exact boundMode38 (lineCont38 (c _) hy) (atCusp38 v.auto a hy)
      (Nat.cast_ne_zero.mpr sf.ne_zero) 0 (by rw [zero_add];exact v.vanish a hy)
  intro e
  by_cases t : 2 ≤ k ∧ Even k
  · subst h
    exact (v.hol rfl).slash t.2 _
  rw [w e t]
  exact Hol38.zero k

theorem atLevel38 (sf : Squarefree n) (F : Field31) :
    F ∈ atLevel33 cusp38 n h k ↔ AtCusps38 n h k (pull33 F) :=
  ⟨fun u => atCusps38 u.1 u.2,fun v => ⟨v.mem sf,v.auto⟩⟩

/- Only squarefree levels are queried by the spectral theorem. -/
def levels38 : CuspSpace32 := fun n h k =>
  if Squarefree n then {F | AtCusps38 n h k (pull33 F)} else atLevel33 cusp38 n h k

theorem levelsEq38 : levels38 = atLevel33 cusp38 := by
  funext n h k
  unfold levels38
  split
  · rename_i sf
    exact Set.ext (fun F => (atLevel38 sf F).symm)
  rfl

def lift38 (V : Resolution34 levels38) : Resolution34 (atLevel33 cusp38) :=
  levelsEq38 ▸ V

end Spec
end Estimate
end MX19
