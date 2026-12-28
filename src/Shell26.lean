import Tile26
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
variable {N : ℕ}
theorem slot_cost (N j : ℕ) (p : ℕ × ℕ) :
    spectrum N (tile j p) ≤ ENNReal.ofReal (10*2^j) := by
  rw [spectrum,Measure.add_apply]
  have nn : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have ht := add_le_add (two_atoms (N:=N) j p) (one_line (N:=N) j p)
  apply ht.trans
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_add (by norm_num)
    (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem tag_div (x : Spectrum N) : tag x ∈ N.divisors ×ˢ N.divisors := by
  cases x with
  | inl y => exact y.2.1.property.1
  | inr y => exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨one_dvd _,(Nat.mem_divisors.mp y.1.property).2⟩,y.1.property⟩

def tiles (N : ℕ) : Tiles (spectrum N) N where
  j := grade
  tile := tile
  meas i := grade_meas (measurableSet_singleton i)
  cover _ x hx := Set.mem_iUnion.mpr ⟨tag x,Set.mem_iUnion.mpr ⟨tag_div x,hx,rfl⟩⟩
  finite j p := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (slot_cost N j p)
  localSize j p := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (slot_cost N j p)).trans
    (ENNReal.toReal_ofReal (by positivity)).le

def integralBK (a : Disc N → ℂ) (b : DivAt N → ℝ → ℂ) :=
  (∑' i, a i) + ∑ m : DivAt N, ∫ t, b m t

theorem integral_spectrum (F : Spectrum N → ℂ) (ha : Summable fun i => ‖F (.inl i)‖)
    (hb : ∀ m, Integrable (fun t => F (line m t))) :
    Integrable F (spectrum N) ∧
    (∫ x, F x ∂spectrum N) = integralBK (fun i => F (.inl i)) (fun m t => F (line m t)) := by
  have h : Integrable F (atoms N) :=
    embAtoms.integrable_map_iff.mpr (integrable_count_iff.mpr ha)
  have g (m : DivAt N) (_ : m ∈ univ) : Integrable F (volume.map (line m)) :=
    (embLine m).integrable_map_iff.mpr (hb m)
  have h' := integrable_finsetSum_measure.mpr g
  refine ⟨integrable_add_measure.mpr ⟨h,h'⟩,?_⟩
  rw [spectrum,integral_add_measure h h',integral_finsetSum_measure g,atoms,
    embAtoms.integral_map,integralBK]
  congr 1
  · have hi : Integrable (fun i : Disc N => F (.inl i)) Measure.count :=
      integrable_count_iff.mpr ha
    rw [integral_countable hi]
    simp [Measure.real]
  · exact sum_congr rfl (fun m _ => (embLine m).integral_map F)

end Spec

end Estimate
end MX19
