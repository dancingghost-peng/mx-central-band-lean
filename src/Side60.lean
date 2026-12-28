import Bounds60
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
namespace Scene
variable (s : Scene) {H : ℕ}

theorem sides (a : s.Coarse H) : (s.side.card:ℝ) ≤ speed H^3 := by
  have hh := a.big.pos
  have hp : 1 ≤ speed H := by linarith [a.big.tiny]
  have he : s.C ⊆ Icc 1 ⌊speed H⌋₊ := fun c hc =>
    mem_Icc.mpr ⟨(s.aux c hc).1.pos,Nat.le_floor (a.aux c hc)⟩
  have h : (s.C.card:ℝ) ≤ speed H := by
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    simpa using Nat.floor_le (show 0 ≤ speed H by linarith)
  unfold side
  apply (Nat.cast_le.mpr (card_biUnion_le ..)).trans
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ s.C, speed H*speed H)
  · refine sum_le_sum ?_
    intro c hc
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (a.big.divisor c ((s.aux_nat a hc).trans (le_self_pow₀ hh (by decide))))
      (a.big.divisor _ (a.x.trans (Nat.pow_le_pow_right hh (by decide)))) (by positivity) (by linarith)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ speed H*speed H)).trans (by ring_nf;try exact le_rfl)

theorem stamps_le (a : s.Coarse H) (b : Tuple) (h : b ∈ s.paths) :
    ((s.stamps b).card:ℝ) ≤ speed H^3 := by
  have hh := a.big.pos
  have hm : 2 ≤ H := by exact_mod_cast (by linarith [a.big.large.big] : (2:ℝ) ≤ H)
  have e := s.valid h
  have hj : b.j₀ ≤ H^2 := by
    unfold Tuple.j₀;split
    · exact one_le_pow₀ hh
    · exact a.short _ e.hj
  have hl : b.l₀ ≤ H^2 := by
    unfold Tuple.l₀;split
    · exact one_le_pow₀ hh
    · exact a.short _ e.hl
  have ht : s.stamps b ⊆ (univ : Finset Bool) ×ˢ range (Nat.log 2 (H^16)+1) := by
    intro m h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨-,h₁,-,h₂⟩ := MX49.in_plane (mem_filter.mp hx).1
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    change Nat.log 2 (b.diff x).natAbs ≤ Nat.log 2 (H^16)
    apply Nat.log_mono_right
    unfold Tuple.diff
    apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul (s.aux_nat a e.hc) hl) (h₁.trans a.u))
      (Nat.mul_le_mul (Nat.mul_le_mul (s.aux_nat a e.he) hj) (h₂.trans a.u))).trans
    apply le_trans _ (Nat.pow_le_pow_right hh (by decide : 5 ≤ 16))
    rw [show H*H^2*H+H*H^2*H=2*H^4 by ring,pow_succ' H 4]
    exact Nat.mul_le_mul_right _ hm
  apply (Nat.cast_le.mpr (card_le_card ht)).trans
  rw [card_product,card_range,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hp := a.big.tiny
  exact (mul_le_mul (by linarith : 2 ≤ speed H) a.big.logs (by positivity) (by linarith)).trans
    (by rw [←sq];exact pow_le_pow_right₀ (by linarith) (by decide))
end Scene
end MX60
