import Switch76
import Damage76
import Beta76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

theorem pointwise (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hl : 0 < l)
    (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q)
    (he : x ∈ pool H X t B) :
    ((reads Q (X-x.prod)).card:ℝ) ≤
      (if bad Y (X-x.prod) then MX53.tau (X-x.prod) else 0) +
      ((switched (chosen X Y w) Q (V H X l u y Z) (X-x.prod)).card:ℝ) +
      (if pass (chosen X y W) (X-x.prod) then
        ((reads (clearQ Y Z Q) (X-x.prod)).card:ℝ) else 0) := by
  by_cases hb : bad Y (X-x.prod)
  · rw [if_pos hb]
    have hm : 0 < X-x.prod := by
      have := (pool_mem he).2.1
      omega
    apply (reads_tau hm Q).trans
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    split <;> positivity
  rw [if_neg hb,zero_add]
  by_cases hp : pass (chosen X y W) (X-x.prod)
  · rw [if_pos hp]
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q h
    obtain ⟨hq',hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq',(unmarked (X:=X) hw (ha q hq') hd hb).1⟩,hd⟩
  rw [if_neg hp,add_zero]
  exact Nat.cast_le.mpr (card_le_card (marked hx hu ht hl hy hw hW hq ha he hb hp))

theorem cover (a : MX53.Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hY : 0 < Y) (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q) (B : ℝ) :
    bill (pool H X t B) X Q ≤ damage Y X +
      (∑ e ∈ centralTags H B, MX72.count H X t e (chosen X Y w) Q (V H X l u y Z)) +
      bill (good H X t B (chosen X y W)) X (clearQ Y Z Q) := by
  unfold bill
  apply (sum_le_sum (s:=pool H X t B) fun x he => pointwise hx hu ht hl hy hw hW hq ha he).trans
  rw [sum_add_distrib,sum_add_distrib,←sum_filter (fun x : Four => pass (chosen X y W) (X-x.prod))]
  have h := a.big
  apply add_le_add_left
  apply add_le_add (bad_pool a ht (by omega) hY (by omega) B)
  rw [pool_sum]
  exact le_rfl

end MX76
