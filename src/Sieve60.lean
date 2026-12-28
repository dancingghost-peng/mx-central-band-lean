import Bij60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace Tape
variable (t : Tape H Q K f z ι)

variable [Nonempty t.Tag]

def sieve : Sieve t.grid where
  omitSet := t.omitSet
  sub := filter_subset _ _
  reps := t.reps
  primes := t.bad
  hit := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  decode := t.parse
  bij := t.parse_bij
  same := by
    intro s hs
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (mem_filter.mp hs).1
    rw [t.parse_cell]
    simp only [Grid.payload,grid,dec_enc]
    rfl
  signs := by
    intro s hs
    obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (mem_filter.mp hs).1
    rw [t.parse_cell]
    change t.sign (dec (enc b)) = (-1:ℂ)^b.2.2.2.val.card * t.sign (dec (enc (t.clean b)))
    rw [dec_enc,dec_enc]
    simp [sign]
end Tape

end MX60
