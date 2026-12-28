import Local45
import Pointwise44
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

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

variable {a : ℕ → ℂ}

def Factors45.raw (S : Factors45 a m) (hp : p.Prime) (hm : 1 ≤ m)
    (z : a 0 = 0) (u : absolute44 a) : RawBB44 p m a where
  w := S.w
  normed := S.one
  bounded := S.sup
  R l := R45 a S.w (p^l)
  G l := S.dualKernel (p^l)
  voronoi := by
    filter_upwards [eventually_ge_atTop S.threshold] with q t
    intro hq r ne l _
    let : Fact q.Prime := ⟨hq⟩
    have k := (S.away q t r).data.reflect
    have h := formula45 S.fixed u k r (pow_pos hp.pos l) (avoid45 hp hq ne l)
    simp only [R45,dualKernel,dif_pos hq,dif_pos (show q.Prime ∧ S.threshold ≤ q ∧ q%4=3 from
      ⟨hq,t,r⟩)]
    exact h
  residues := by
    have c := S.ordinary.pos
    refine ⟨reserve45 m S.ordinary.C,by unfold reserve45; positivity,?_⟩
    filter_upwards [eventually_ge_atTop S.threshold] with q t
    intro hq r ne l _
    let : Fact q.Prime := ⟨hq⟩
    rw [R45,dif_pos hq]
    exact pole45 S.ordinary (S.away q t r).data.prime z (pow_pos hp.pos l) (avoid45 hp hq ne l)
  propOne := by
    intro δ hd _
    refine ⟨_, budgetPos45 S.fixed S.arch m δ,?_⟩
    filter_upwards [eventually_ge_atTop S.threshold] with q t
    intro hq r ne l _ b hb
    let : Fact q.Prime := ⟨hq⟩
    let e := S.away q t r
    have y := rawKernel45 S.fixed (S.arch.rotate e.phase) hm e.data.ne e.data.kl
      (avoid45 hp hq ne l) (pow_pos hp.pos l) hb hd
    rw [rotateBudget45 _ _ e.unitary] at y
    rw [dualKernel,dif_pos (show q.Prime ∧ S.threshold ≤ q ∧ q%4 = 3 from ⟨hq,t,r⟩)]
    rw [Nat.cast_pow] at y
    exact y

end Spec
end Estimate
end MX19
