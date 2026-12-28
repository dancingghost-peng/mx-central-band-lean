import Opened
import Remainder
import Bessel
open MeasureTheory Real FourierTransform
open scoped FourierTransform
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {C T : ℝ} {m : ℂ → ℂ} {level P d e N L : ℕ}

/-- Both Poisson transforms in the original physical coordinates. -/
def twice (b : Scale) (T : ℝ) (p q : Test) (d e : ℕ) (a : ℤ)
    (i : SpectrumGrid level) :=
  𝓕 (partialY (b.opened (logKernel T) p q d e a i.1) i.2.1) (i.2.2:ℝ)

theorem frequency18 (mg : MellinData (logKernel T) m C)
    (b : Scale) (p q : Test) (d e : ℕ) (a : ℤ) (u : UnitIndex level) (n k : ℤ) :
    ‖twice b T p q d e a (u,n,k)‖ ≤
      b.limit (testCost p q C) (b.bin u.c (u.point b.r d e a k n)) := by
  unfold twice
  rw [b.identified (logKernel T) p q d e a (one_dvd level) u n k]
  exact b.entry mg.raw.toBK p q u.hc (l:=u.point b.r d e a k n) rfl

theorem infinite18 (mg : MellinData (logKernel T) m C)
    (b : Scale) (p q : Test) (a : ℤ) (hl : P ∣ level)
    (g : RangeData b P d e N L) (J : ℕ) :
    Summable (twice b T p q d e a (level:=level)) ∧
    ∑' i : SpectrumGrid level, (if J ≤ (grid b P d e level a hl).shell i then
      ‖twice b T p q d e a i‖ else 0) ≤
    2 * Lattice.rate b d P N L (testCost p q C) * (1/2:ℝ)^J := by
  let f := grid b P d e level a hl
  have he : twice b T p q d e a (level:=level) = f.output (logKernel T) p q := by
    funext i
    exact b.identified (logKernel T) p q d e a hl i.1 i.2.1 i.2.2
  rw [he]
  exact ⟨(f.absolute mg.raw.toBK p q g).1,f.absolute_tail mg.raw.toBK p q g J⟩
end MX18
