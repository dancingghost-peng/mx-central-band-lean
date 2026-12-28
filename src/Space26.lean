import Literature25
import Mathlib.MeasureTheory.Function.Floor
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

namespace Spec

open scoped ENNReal
abbrev PairAt (N : ℕ) := {p : ℕ × ℕ // p ∈ N.divisors ×ˢ N.divisors ∧ p.1*p.2 ∣ N}
abbrev Disc (N : ℕ) := ℕ × PairAt N × Bool
abbrev DivAt (N : ℕ) := ↥N.divisors
abbrev Spectrum (N : ℕ) := Disc N ⊕ (DivAt N × ℝ)
variable {N : ℕ}
def line (M : DivAt N) (t : ℝ) : Spectrum N := .inr (M,t)
def boxJ (t : ℝ) := Nat.log 2 ⌊|2*t|⌋₊
def grade : Spectrum N → ℕ := Sum.elim Prod.fst (fun p => boxJ p.2)
def tag : Spectrum N → ℕ × ℕ := Sum.elim (fun d => d.2.1.val) (fun p => (1,p.1.val))
def tile (j : ℕ) (p : ℕ × ℕ) : Set (Spectrum N) := {o | grade o = j ∧ tag o = p}
def atoms (N : ℕ) : Measure (Spectrum N) :=
  (Measure.count : Measure (Disc N)).map Sum.inl
def spectrum (N : ℕ) : Measure (Spectrum N) :=
  atoms N + ∑ M : DivAt N, volume.map (line M)
theorem embAtoms : MeasurableEmbedding (Sum.inl : Disc N → Spectrum N) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ h => by simpa⟩
theorem embLine (M : DivAt N) : MeasurableEmbedding (line M) := by
  have h : MeasurableEmbedding (Sum.inr : (DivAt N × ℝ) → Spectrum N) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ h => by simpa⟩
  exact h.comp (measurableEmbedding_prodMk_left M)

theorem grade_meas : Measurable (grade : Spectrum N → ℕ) :=
  measurable_fst.sumElim ((measurable_of_countable (Nat.log 2)).comp
    (show Measurable (fun p : DivAt N × ℝ => ⌊|2*p.2|⌋₊) from
      (show Measurable (fun p : DivAt N × ℝ => |2*p.2|) by fun_prop).nat_floor))
theorem tag_meas : Measurable (tag : Spectrum N → ℕ × ℕ) :=
  (measurable_of_countable _).sumElim
    (measurable_const.prodMk ((measurable_of_countable Subtype.val).comp measurable_fst))
theorem tile_meas (j : ℕ) (p : ℕ × ℕ) : MeasurableSet (tile (N:=N) j p) :=
  (grade_meas (measurableSet_singleton j)).inter (tag_meas (measurableSet_singleton p))
theorem shell_hi (t : ℝ) : |2*t| < 2 * 2^boxJ t := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊|2*t|⌋₊
  rw [pow_succ'] at h
  have e := (Nat.floor_lt (by positivity : (0:ℝ) ≤ |2*t|)).mp h
  push_cast at e
  exact e
theorem shell_low (t : ℝ) (h : boxJ t ≠ 0) : (2:ℝ)^boxJ t ≤ |2*t| := by
  have nh : ⌊|2*t|⌋₊ ≠ 0 := by
    intro e; apply h; rw [boxJ,e,Nat.log_zero_right]
  exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 nh)
    (Nat.floor_le (by positivity))

end Spec

end Estimate
end MX19
