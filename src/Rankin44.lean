import Small44
import Major44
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
/-- A majorant obtained from 25 slots. -/
structure Divisor44 where
  d : ℕ → ℂ
  mult : Mult44 d
  abs : absolute44 d
  size : ∀ {p m : ℕ}, p.Prime → 0 < m → ((shell41 m).card:ℝ) ≤ ‖d (p^m)‖

/-- The incomplete Rankin--Selberg product for exactly the same component. -/
structure RS44 (C : Catalog44) where
  mult : ∀ i, Mult44 (C.coeff i)
  rankin : C.Label → ℕ → ℂ
  product : ∀ i, Mult44 (rankin i)
  abs : ∀ i, absolute44 (rankin i)
  euler : ∀ {i p J s}, p.Prime → C.atPlace i p J s → ∀ m, rankin i (p^m) = rs44 J s m

theorem Fourth44.converges {C : Catalog44} {L : ℕ → ℝ} (B : Fourth44 C n L)
    (D : Divisor44) (R : RS44 C) (j : Fin B.d) : absolute44 (C.coeff (B.parts j)) := by
  apply compare44 (C.zero _) (R.mult _) D.mult (R.product (B.parts j)) D.abs (R.abs _)
  intro p m hp hm
  by_cases u : p ∣ n
  · left
    rw [B.bad j hp u hm,norm_zero]
    exact norm_nonneg _
  obtain ⟨z,w,e,r⟩ := rootPair41 (L p)
  obtain ⟨f,_,a⟩ := B.places hp u z w e r
  rw [C.euler hp (a j),R.euler hp (a j)]
  exact (major44 (fibre44 f j) m e r).imp_left (fun t => t.trans (D.size hp hm))

end Spec
end Estimate
end MX19
