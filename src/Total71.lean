import Move71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

theorem cpos : 0 < cost := by
  have := MX53.bp
  unfold cost;positivity

theorem total71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ E ⊆ Ttags H,
    (∑ q ∈ band (moduli H X B) d, ‖part H X t q E‖) ≤
      cost * size H 10 := by
  filter_upwards [transfer71 base arith refs ls sw B,MX53.room53] with H h a
  intro X t d hx hu ht hb E he
  have hl := a.pos
  have hp := cpos
  let S := band (moduli H X B) d
  apply le_trans (b:=∑ q ∈ S, ∑ e ∈ E, ‖-(1:ℂ)/4 * highTile H t X q e‖)
  · apply sum_le_sum
    intro q _
    rw [part,mul_sum]
    exact norm_sum_le ..
  rw [sum_comm]
  apply le_trans (b:= ∑ _e ∈ E, cost * size H 18)
  · exact sum_le_sum fun e ha => h hx hu ht hb e (he ha)
  rw [sum_const,nsmul_eq_mul]
  have hc : (E.card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (he.trans (filter_subset ..)))).trans (MX55.tag_bound a)
  apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ cost * size H 18 by unfold size;positivity)).trans
  apply le_of_eq
  unfold size;field_simp

theorem difference (H X t q : ℕ) :
    |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖| ≤
      ‖part H X t q (Ttags H)‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [partition,add_sub_cancel_right]

theorem remainder71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖|) ≤ cost * size H 10 := by
  filter_upwards [total71 base arith refs ls sw B] with H h
  intro X t d hx hu ht hb
  exact (sum_le_sum fun q _ => difference H X t q).trans
    (h hx hu ht hb _ (Finset.Subset.refl _))

theorem global71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    (∑ q ∈ moduli H X B,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖|) ≤ cost * size H 8 := by
  filter_upwards [remainder71 base arith refs ls sw B,MX53.room53] with H h a
  intro X t hx hu ht
  have hl := a.pos
  have hp := cpos
  let Q := moduli H X B
  rw [← sum_fiberwise_of_maps_to (s:=Q) (t:=bands Q) (g:=Nat.log 2)
    (fun q hq => mem_image_of_mem _ hq)]
  apply le_trans (b:=∑ _d ∈ bands Q, cost * size H 10)
  · exact sum_le_sum fun d hd => h hx hu ht hd
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((MX53.counts a).2 X B)
    (show 0 ≤ cost * size H 10 by unfold size;positivity)).trans
  apply le_of_eq
  unfold size;field_simp
end MX71
