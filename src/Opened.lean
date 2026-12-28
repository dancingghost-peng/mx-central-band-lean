import Physical
import Lifts
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
namespace Scale
variable {level : ℕ} (b : Scale) (K : ℝ → ℂ) (p q : Test) (d e : ℕ) (a : ℤ)

def opened (u : UnitIndex level) :=
  tile K p q b.Y (2*Real.log (b.R/u.c)) (u.alpha b.r d a) (u.beta b.r e a) u.c

def physicalSum (S : Finset ℤ) (u : UnitIndex level) : ℂ :=
  ∑ i ∈ S, ∑' j : ℤ, b.opened K p q d e a u i j

variable {P N L : ℕ} {C : ℝ}

theorem identified (hl : P ∣ level) (u : UnitIndex level) (n m : ℤ) :
    𝓕 (partialY (b.opened K p q d e a u) n) (m:ℝ) =
    (grid b P d e level a hl).output K p q (u,n,m) := by
  unfold opened
  rw [transform_tile _ _ _ b.hy]
  change _ = b.term K p q u.c (u.point b.r d e a m n)
  rw [term,(u.phases b d e a m n).1,(u.phases b d e a m n).2,coeffI]

/-- Exact double Poisson, absolute convergence of all transformed
indices together, and the bound for one fixed pair d,d'. -/
theorem opened_bound (hl : P ∣ level) (h : BK K C) (g : RangeData b P d e N L)
    (S : Finset ℤ) (hs : ∀ u : UnitIndex level, PSReady (b.opened K p q d e a u) S) :
    Summable (b.physicalSum K p q d e a S (level:=level)) ∧
    ‖∑' u : UnitIndex level, b.physicalSum K p q d e a S u‖ ≤
      2 * Lattice.rate b d P N L (testCost p q C) := by
  let f := (grid b P d e level a hl).output K p q
  obtain ⟨hf,hu⟩ := (grid b P d e level a hl).absolute h p q g
  have he : b.physicalSum K p q d e a S (level:=level) = fun u => ∑' v : ℤ × ℤ, f (u,v) := by
    funext u
    rw [physicalSum,poisson_two (hs u),(hf.prod_factor u).tsum_prod]
    apply tsum_congr
    intro n
    apply tsum_congr
    intro m
    exact b.identified K p q d e a hl u n m
  rw [he,← hf.tsum_prod]
  exact ⟨hf.prod, (norm_tsum_le_tsum_norm hf.norm).trans hu⟩
end Scale
end MX18
