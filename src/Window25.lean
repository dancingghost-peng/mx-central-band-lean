import Row25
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
def Profile.cost (f : Profile I) := Classical.choose (f.physical_bound 227)

structure Window (c : Strip23) (f : Profile I) (q : Test)
    {H : ℕ} {U L E : ℝ} (b : Budget H U L) (he : 0 ≤ E) (Q : ℝ) (μ : Measure Ω) where
  Z : ℝ
  x : 0 < c.X
  d : ∀ i ∈ c.D, 0 < i
  small : c.r.natAbs ≤ H^16
  rows : ∀ y : ℝ, c.Active y → ∀ s ∈ c.levels,
    Row c.X c.P s c.r.natAbs c.sgn c.D c.S (c.F y) c.A c.φ c.Y Z b he μ
  samples : ∀ y, c.Active y → ∀ i ∈ insert 0 c.D, f.Sample L (c.F y i)
  translate : ∃ u : ℝ, ∀ x, c.φ.f x = q.f (x+u)
  fee : motherFee q ≤ U
  rate : f.cost ≤ U
  support : Set ℝ
  ms : MeasurableSet support
  fin : volume support ≠ ⊤
  length : volume.real support ≤ U*Q
  pq : 0 < Q
  cover : ∀ y, c.Active y → y ∈ support

namespace Window
variable (w : Window c f q b he Q μ)
def data : RealBlock c 224 μ where
  Z := w.Z
  rows y hy s hs := (w.rows y hy s hs).data
  hx := w.x
  hd := w.d
  K := U^132*L^204*E
  hk := by have := b.up; have := b.pos; have := he; positivity
  uniform y hy s hs := (w.rows y hy s hs).price
  dom := w.support.indicator (fun _ => U*L^227)
  hd₀ := (integrableOn_const w.fin).integrable_indicator w.ms
  hn y := Set.indicator_nonneg (fun _ _ => by have := b.up; have := b.pos; positivity) _
  major y hy := by
    rw [Set.indicator_of_mem (w.cover y hy)]
    have h := (Classical.choose_spec (f.physical_bound 227)).2 L b.pos c.D (c.F y) (w.samples y hy)
    exact h.trans (mul_le_mul_of_nonneg_right w.rate (by have := b.pos; positivity))

def main := Q*(target c.D c.X c.P c.r.natAbs c.Y w.Z*E)
theorem main_nn : 0 ≤ w.main := by
  have := w.pq
  have := he
  unfold main target
  positivity
theorem value : w.data.cost ≤ U^137*L^431*w.main := by
  have hu := b.up
  have hl := b.pos
  have h₀ := he
  have h₁ := w.pq
  have h₂ : (2:ℝ) ≤ U := by linarith [b.sml.1]
  have hv := (level_count c).trans (b.sml.tau w.small)
  have hm := (mat_price w.fee w.translate).1
  have hm' := Expansion.mass_nn c.φ 224
  have ht : 0 ≤ target c.D c.X c.P c.r.natAbs c.Y w.Z := by unfold target; positivity
  have hw := w.length
  change RealBlock.count c * ((U^132*L^204*E*(2*target c.D c.X c.P c.r.natAbs c.Y w.Z)*
    Expansion.mass c.φ 224) * ∫ y : ℝ, w.support.indicator (fun _ => U*L^227) y) ≤ _
  rw [integral_indicator w.ms,setIntegral_const,smul_eq_mul]
  apply le_trans (b:=U * ((U^132*L^204*E*(U*target c.D c.X c.P c.r.natAbs c.Y w.Z)*U) *
    (U*Q*(U*L^227))))
  · gcongr
  exact le_of_eq (by unfold main; ring)

theorem charged (hm : AEStronglyMeasurable w.data.spectra.price volume) :
    ‖c.block‖ ≤ U^137*L^431*w.main :=
  (w.data.eight_bound hm).trans w.value
end Window
end Estimate
end MX19
