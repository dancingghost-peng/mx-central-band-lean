import Transfer83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

open MX55 (size activeTags)
theorem stayed_sub (H t : ℕ) : MX78.stayed H t ⊆ activeTags H := by
  intro e he
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1).1

theorem tags_quota (h : Env H B) (t : ℕ) :
    ((MX78.stayed H t).card:ℝ) * size H 11 ≤ MX76.quota H B := by
  have h₁ : MX76.U H ((MX78.stayed H t).card:ℝ) 0 8 := by
    refine ⟨h.room,Nat.cast_nonneg _,?_⟩
    rw [Real.rpow_zero,one_mul,show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast]
    exact (Nat.cast_le.mpr (card_le_card (stayed_sub H t))).trans (MX55.tag_bound h.room)
  exact MX76.price_quota h ((h₁.mul (MX76.sizeU h.room 11)).relax (by norm_num) (by norm_num))

theorem isolate (h : Env H B)
    (hs : MX76.quota H B < ∑ q∈Q, |MX72.signed H X t q (MX78.stayed H t)|) :
    ∃ e ∈ MX78.stayed H t, (active55 H t e).Nonempty ∧
      size H 11 < ∑ q∈Q, |MX72.unitSum H X t q e| := by
  have hp := h.room.pos
  by_contra! fail
  apply hs.not_ge
  apply le_trans (b:= ∑ q∈Q, ∑ e ∈ MX78.stayed H t, |MX72.unitSum H X t q e|)
  · exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  apply le_trans _ (tags_quota h t)
  rw [← nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro e he
  rcases (active55 H t e).eq_empty_or_nonempty with he'|he'
  · simp only [MX72.unitSum,MX72.keep,he',filter_empty,sum_empty,mul_zero,abs_zero]
    simp only [sum_const_zero]
    exact (MX76.sizeU h.room 11).nn
  exact fail e he he'

theorem find_tag (B : ℝ) (sw : SW) (abl : Analytic83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    3*MX76.quota H B < ∑ q∈Q, |MX72.signed H X t q (MX78.outside H)| →
    ∃ e ∈ MX78.stayed H t, (active55 H t e).Nonempty ∧
      size H 11 < ∑ q∈Q, |MX72.unitSum H X t q e| := by
  filter_upwards [environs B,compare83 B sw abl] with H h hc
  intro X t Q hx hu hq ht hh
  have he := (abs_le.mp (hc hx hu ht 3 Q hq)).2
  simp only [MX77.leftWide,left83,if_true] at he
  apply isolate h
  change 3*MX76.quota H B < ∑ q∈Q, |MX72.signed H X t q (MX77.outside H (breadth H))| at hh
  linarith only [hh,he]

end MX83

