import Direct95
import Lift95
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

open MX95

/-- No ready spectral list and no full L² gap in this construction. -/
theorem regular_gap (a : Fourth) (sf : Squarefree n) (r : Regular43 n l f)
    (d : f ≠ 0) (p : 0 < l) : 975/4096 ≤ l := by
  by_cases q : l < 1/4
  · have m : MemLp f 2 (area43 n) := regular38.lp sf (r.atCusps.mem sf) r.auto
    exact ks_cusp a sf (show Exceptional n l f from
      ⟨r.auto,m,r.cont,d,r.equation,p,q⟩) r.mean
  linarith

def discrete (d : Index95) (t : Fourth) : Discrete39 where
  E := d.E
  ν := d.ν
  distinct := d.inj
  count n sf H := by
    rw [show d.E n false = (d.A n sf).block d.ν from funext (d.maass sf)]
    refine ((finite_window (d.A n sf) H).preimage d.inj.injOn).subset ?_
    exact fun i h => ⟨((d.A n sf).nonempty i).mp h.1,h.2⟩
  bound {n} sf i := by
    rw [d.maass sf]
    intro h
    obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (((d.A n sf).nonempty i).mp h)
    obtain ⟨g,_,v,j,p⟩ := (d.A n sf).regular m ne
    linarith [regular_gap t sf v j p]
  pde sf i := d.eqn sf i
  dense sf := by
    intro h k G g ε he
    exact d.approx sf g he

def surface (a : Fourth) : Discrete39 :=
  discrete (numbered energies (v43 sturm)) a

/-- Produce the physical orthonormal basis before any trace formulas. -/
theorem build (a : Fourth) (D : DeligneStatement) (K : Satake) :
    ∃ s : Seeds32, Ready42 s := by
  let B := (surface a).decomp.blocks
  let T := (B.modes reg38).chain regular38 reg38 B.first40
    (MX86.rootGood B (roots (rp D) K))
  exact ⟨T.build.seeds, B.ready42 T⟩

end MX96
