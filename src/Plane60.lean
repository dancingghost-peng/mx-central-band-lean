import Lane60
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

namespace Lane
variable (s : Lane)
theorem det_positive {x : MX59.Pair} (hx : x ∈ s.E) :
    0 < det s.a s.e s.j s.U x ∧ Nat.log 2 (s.lab x) = s.bandId :=
  (mem_filter.mp hx).2

theorem lab_pos {x : MX59.Pair} (hx : x ∈ s.E) : 0 < s.lab x :=
  by have := (s.det_positive hx).1;unfold lab MX59.label;omega

theorem label_band : Band s.labels s.Z := by
  refine ⟨by unfold Z; linarith [base_half s.bandId],?_⟩
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  exact inside (s.lab_pos hx) (s.det_positive hx).2

theorem plane : Plane58 s.a s.e s.j s.U ⌈s.Z⌉₊ s.E s.labels := by
  refine ⟨s.cp,Nat.mul_pos s.he s.hj,?_,fun _ h => (s.det_positive h).1,?_,
    fun _ h => mem_image_of_mem s.lab h⟩
  · intro x h
    exact Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp
      (mem_product.mp (mem_filter.mp h).1).1).2)
  · intro x h
    have hl := (s.label_band.2 _ (mem_image_of_mem s.lab h)).2
    change s.lab x ≤ 2*⌈s.Z⌉₊
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil s.Z) (by norm_num))

theorem signed_det {x : MX59.Pair} (hx : x ∈ s.E) :
    s.D x = direction s.flip (s.lab x) := by
  have h : (s.lab x:ℤ) = det s.a s.e s.j s.U x := Int.toNat_of_nonneg (s.det_positive hx).1.le
  rw [h,D,det]
  cases he : s.flip <;> simp [Lane.h,he,direction];ring

theorem argument {x : MX59.Pair} (hx : x ∈ s.E) (neg : Bool) :
    -(s.A:ℤ)*s.D x = direction neg (s.sg neg*((s.A*s.lab x:ℕ):ℤ)) := by
  rw [s.signed_det hx]
  unfold sg;cases neg <;> cases s.flip <;> simp [direction]

theorem arg_abs {x : MX59.Pair} (hx : x ∈ s.E) :
    (-(s.A:ℤ)*s.D x).natAbs = s.A*s.lab x := by
  rw [s.signed_det hx]; cases s.flip <;> simp [direction,Int.natAbs_mul]

theorem miss {w : Finset ℕ} {c : ℕ} (h : c ∉ s.mods)
    (hc : 0 < c) (hd : factor w*s.P ∣ c) : (phi s.K s.P).f (log c) = 0 := by
  obtain ⟨k,hk⟩ := (dvd_mul_left s.P (factor w)).trans hd
  rw [mul_comm] at hk
  subst c
  apply phi_out _ s.hp
  · intro h';exact h (mem_image.mpr ⟨k,h',rfl⟩)
  · exact Nat.pos_of_mul_pos_right hc
end Lane

end MX60
