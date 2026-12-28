import Envelope25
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


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
structure Tiles (μ : Measure Ω) (N : ℕ) where
  j : Ω → ℕ
  tile : ℕ → ℕ × ℕ → Set Ω
  meas : ∀ i, MeasurableSet {o | j o = i}
  cover : ∀ i, {o | j o = i} ⊆ ⋃ m ∈ N.divisors ×ˢ N.divisors, tile i m
  finite : ∀ i m, μ (tile i m) ≠ ⊤
  localSize : ∀ i m, μ.real (tile i m) ≤ 10*2^i

namespace Tiles
variable {N : ℕ} (a : Tiles μ N)

def shells : Shells μ where
  j := a.j
  count := 10*(N.divisors.card:ℝ)^2
  nn := by positivity
  meas := a.meas
  fin i := ne_of_lt ((measure_mono (a.cover i)).trans_lt
    (measure_biUnion_lt_top (N.divisors ×ˢ N.divisors).finite_toSet
      (fun m _ => lt_top_iff_ne_top.mpr (a.finite i m))))
  size i := by
    let D := N.divisors ×ˢ N.divisors
    have hf : μ (⋃ m ∈ D, a.tile i m) < ⊤ :=
      measure_biUnion_lt_top D.finite_toSet (fun m _ => lt_top_iff_ne_top.mpr (a.finite i m))
    apply (measureReal_mono (a.cover i) hf.ne).trans
    apply (measureReal_biUnion_finset_le D (a.tile i)).trans
    apply (sum_le_sum (fun m (_ : m ∈ D) => a.localSize i m)).trans
    rw [sum_const,nsmul_eq_mul,card_product]
    push_cast
    exact le_of_eq (by ring)

theorem count {H : ℕ} {U : ℝ} (z : soft H U) (h : N ≤ H^16) : a.shells.count ≤ U^3 := by
  change 10*(N.divisors.card:ℝ)^2 ≤ _
  rw [pow_succ' U 2]
  exact mul_le_mul (by linarith [z.1]) (pow_le_pow_left₀ (by positivity) (z.tau h) _) (by positivity)
    (zero_le_one.trans z.big)
end Tiles
end Estimate
end MX19
