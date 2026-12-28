import Space26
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
theorem two_atoms (j : ℕ) (p : ℕ × ℕ) : atoms N (tile j p) ≤ 2 := by
  rw [atoms,Measure.map_apply measurable_inl (tile_meas j p)]
  by_cases h : ∃ d : PairAt N, d.val = p
  · obtain ⟨d,rfl⟩ := h
    let B : Finset (Disc N) := {(j,d,false),(j,d,true)}
    have he : Sum.inl ⁻¹' (tile j d.val : Set (Spectrum N)) ⊆ (B:Set (Disc N)) := by
      rintro ⟨j',d',z⟩ h
      change j' = j ∧ d'.val = d.val at h
      have e := Subtype.ext h.2
      cases z <;> simp [B,h.1,e]
    apply (measure_mono he).trans
    rw [Measure.count_apply_finset]
    simp [B]
  have he : Sum.inl ⁻¹' (tile j p : Set (Spectrum N)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun d hd => h ⟨d.2.1,hd.2⟩
  simp [he]

theorem one_line (j : ℕ) (p : ℕ × ℕ) :
    (∑ M : DivAt N, volume.map (line M)) (tile j p) ≤ ENNReal.ofReal (2*2^j) := by
  rw [Measure.finsetSum_apply]
  have hz (M : DivAt N) (h : M.val ≠ p.2) :
      volume.map (line M) (tile j p) = 0 := by
    rw [Measure.map_apply (embLine M).measurable (tile_meas j p)]
    have he : line M ⁻¹' tile j p = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => h (congrArg Prod.snd ht.2)
    rw [he,measure_empty]
  by_cases h : p.2 ∈ N.divisors
  · let M : DivAt N := ⟨p.2,h⟩
    rw [sum_eq_single M (fun b _ ne => hz b (fun e => ne (Subtype.ext e)))
      (by simp),Measure.map_apply (embLine M).measurable (tile_meas j p)]
    have he : line M ⁻¹' tile j p ⊆ Set.Icc (-(2:ℝ)^j) ((2:ℝ)^j) := by
      intro t ht
      have h₁ := shell_hi t
      have h₂ : boxJ t = j := ht.1
      rw [h₂] at h₁
      obtain ⟨u,v⟩ := abs_lt.mp h₁
      exact ⟨by linarith,by linarith⟩
    apply (measure_mono he).trans
    rw [Real.volume_Icc]
    exact le_of_eq (by congr 1;ring)
  rw [sum_eq_zero (fun i _ => hz i (by intro e; exact h (e ▸ i.property)))]
  exact bot_le

end Spec

end Estimate
end MX19
