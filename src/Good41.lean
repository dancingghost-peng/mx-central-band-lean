import Sharp41
import Lift41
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
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
structure Classical41 : Prop where
  hol : ∀ {n k p : ℕ}, Squarefree n → 2 ≤ k → Even k → p.Prime → ¬ p ∣ n →
    Nonempty (Cohom41 n k p)
  maass : ∀ {n k p : ℕ} {ν : ℝ} {F : Field31} {L : ℕ → ℝ},
    Squarefree n → Source41 n false k ν F L → p.Prime → ¬ p ∣ n →
    ∀ t : ℝ, 0 < t → scaled31 F 1 t ≠ 0 → ∀ x : ℝ, 1 < |x| →
      x+x⁻¹ = ratio41 F p t → Nonempty (Lift41 p x)

theorem Classical41.sharp (C : Classical41) {ν : ℝ} {L : ℕ → ℝ} (sf : Squarefree n)
    (s : Source41 n h k ν F L) (hp : p.Prime) (v : ¬ p ∣ n) :
    |L p| ≤ (p:ℝ)^theta31 h + ((p:ℝ)^theta31 h)⁻¹ := by
  cases h
  · obtain ⟨t,ht,nz⟩ := s.sample
    apply realTrace41 (radius41 hp false)
    intro x gt e
    obtain ⟨B⟩ := C.maass sf s hp v t ht nz x gt (e.trans (s.ratio hp ht nz).symm)
    exact (B.amplify hp).bound hp
  have b : 2 ≤ k ∧ Even k := s.valid
  obtain ⟨U⟩ := C.hol sf b.1 b.2 hp v
  have z := frobPair41 U hp s
  apply (pairIff41 (radius41 hp true)).mp
  simpa [theta31] using z

theorem Blocks37.good41 {V : Resolution34 U39} (A : Blocks37 V) (C : Classical41)
    (sf : Squarefree n) (h : Bool) (i : ℕ) :
    Piece34.Good36 ((A.modes reg38).ops regular38 reg38 sf h i) := by
  apply (Piece34.goodIff41 _).mpr
  intro j p hp v
  have e := C.sharp sf (A.source41 sf h i j) hp v
  rw [Piece34.tab36,dif_pos hp] at e
  exact e
end Spec
end Estimate
end MX19
