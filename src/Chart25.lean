import Position25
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] 
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : ℕ} {U L E Q : ℝ} {b : Budget H U L} {he : 0 ≤ E}
variable {c : Strip23} {f : Profile I} {q : Test}
/-- Fixed mother functions, bounded coordinates and the primitive
spectral pieces. No bound on a physical derivative or a total bill. -/
structure Chart (c : Strip23) (m : Mother) (q : Test)
    {H : ℕ} {U L : ℝ} (b : Budget H U L) (Q : ℝ) (μ : Measure Ω) where
  Z : ℝ
  R₀ : ℝ
  he : 0 ≤ exceptional c.Y Z R₀
  x : 0 < c.X
  d : ∀ i ∈ c.D, 0 < i
  small : c.r.natAbs ≤ H^16
  rows : ∀ y : ℝ, c.Active y → ∀ s ∈ c.levels,
    Row c.X c.P s c.r.natAbs c.sgn c.D c.S (c.F y) c.A c.φ c.Y Z b he μ
  pos : ∀ y, c.Active y → ∀ i ∈ insert 0 c.D,
    m.Position c.src c.r c.v i L y
  translate : ∃ u : ℝ, ∀ x, c.φ.f x = q.f (x+u)
  pq : 0 < Q
  active : ∀ y, c.Active y → y ∈ Set.Icc 0 (U*Q)

namespace Chart
variable {m : Mother} (w : Chart c m q b Q μ)
def price (m : Mother) (q : Test) := max m.profile.cost (motherFee q)
def window (hc : price m q ≤ U) : Window c m.profile q b w.he Q μ where
  Z := w.Z
  x := w.x
  d := w.d
  small := w.small
  rows := w.rows
  samples y hy i hi := (w.pos y hy i hi).sample
  translate := w.translate
  fee := (max_le_iff.mp hc).2
  rate := (max_le_iff.mp hc).1
  support := Set.Icc 0 (U*Q)
  ms := measurableSet_Icc
  fin := measure_Icc_lt_top.ne
  length := by have := w.pq; have := b.up; simp [Real.volume_real_Icc,show 0 ≤ U*Q by positivity]
  pq := w.pq
  cover := w.active

def reference := Q*(target c.D c.X c.P c.r.natAbs c.Y w.Z*exceptional c.Y w.Z w.R₀)
def measurable (hc : price m q ≤ U) := AEStronglyMeasurable (w.window hc).data.spectra.price volume
end Chart
end Estimate
end MX19
