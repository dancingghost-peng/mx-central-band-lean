import Joint24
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

open ArithmeticFunction
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
structure RealBlock (b : Strip23) (m : ℕ) (μ : Measure Ω) where
  Z : ℝ
  rows : ∀ y : ℝ, b.Active y → ∀ s ∈ b.levels,
    Expansion b.X b.P s b.r.natAbs b.sgn b.D b.S (b.F y) b.A b.φ m b.Y Z μ
  hx : 0 < b.X
  hd : ∀ d ∈ b.D, 0 < d
  K : ℝ
  hk : 0 ≤ K
  uniform : ∀ y h s hs, (rows y h s hs).coeff ≤ K
  dom : ℝ → ℝ
  hd₀ : Integrable dom
  hn : ∀ y, 0 ≤ dom y
  major : ∀ y, b.Active y → physical b.D (b.F y) (m+3) ≤ dom y

namespace RealBlock
variable {b : Strip23} {m : ℕ} (d : RealBlock b m μ)
def spectra : b.Spectra m μ where
  hx := d.hx
  hd := d.hd
  data y h s hs := (d.rows y h s hs).toTransform
  integrable y h s hs := (d.rows y h s hs).joint.1

def count (b : Strip23) := ∑ s ∈ b.levels.attach, ‖(moebius s.val:ℂ)‖
def factor := d.K * (2*target b.D b.X b.P b.r.natAbs b.Y d.Z) * Expansion.mass b.φ m
def cost := count b * (d.factor * ∫ y, d.dom y)
theorem majorize (y : ℝ) :
    0 ≤ d.spectra.price y ∧ d.spectra.price y ≤ count b * (d.factor * d.dom y) := by
  have ht : 0 ≤ 2 * target b.D b.X b.P b.r.natAbs b.Y d.Z := by unfold target; positivity
  have hc : 0 ≤ count b := sum_nonneg fun _ _ => norm_nonneg _
  have hf : 0 ≤ d.factor := mul_nonneg (mul_nonneg d.hk ht) (Expansion.mass_nn _ _)
  unfold Strip23.Spectra.price
  split
  · rename_i hy
    constructor
    · apply sum_nonneg
      intro s _
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (physical_ge ..).1.le
        (d.rows y hy s.val s.property).joint.2.1)
    unfold count
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_comm d.factor]
    apply mul_le_mul (d.major y hy) _ (d.rows y hy s.val s.property).joint.2.1 (d.hn y)
    exact (d.rows y hy s.val s.property).joint.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (d.uniform y hy _ _) ht) (Expansion.mass_nn _ _))
  · exact ⟨le_rfl,mul_nonneg hc (mul_nonneg hf (d.hn y))⟩

theorem pay (hm : AEStronglyMeasurable d.spectra.price volume) :
    Integrable d.spectra.price ∧ (∫ y, d.spectra.price y) ≤ d.cost := by
  have hi := (d.hd₀.const_mul d.factor).const_mul (count b)
  have hj : Integrable d.spectra.price := by
    apply hi.mono' hm
    filter_upwards with y
    rw [Real.norm_of_nonneg (d.majorize y).1]
    exact (d.majorize y).2
  refine ⟨hj,(integral_mono hj hi (fun y => (d.majorize y).2)).trans ?_⟩
  rw [integral_const_mul,integral_const_mul]
  exact le_rfl

theorem eight_bound (hm : AEStronglyMeasurable d.spectra.price volume) : ‖b.block‖ ≤ d.cost :=
  (d.spectra.bound (d.pay hm).1).trans (d.pay hm).2
end RealBlock
end Estimate
end MX19
