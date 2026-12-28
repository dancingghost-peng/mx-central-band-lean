import Wraps82
import Square82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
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

abbrev Block := ℕ × ℝ × ℝ
abbrev Site := ℕ × ℕ
def window (c : Block) (i : Site) :=
  if i.1.gcd i.2 = c.1 then bump (i.1/c.2.1) * bump (i.2/c.2.2) else 0
def plane (H : ℕ) (B : ℝ) := space H B ×ˢ space H B
def tag (i : Site) : Block := (i.1.gcd i.2,wraps i.1,wraps i.2)

theorem window_rng (c : Block) (i : Site) : 0≤window c i ∧ window c i≤1 := by
  unfold window
  split
  · exact ⟨mul_nonneg (bump_rng _).1 (bump_rng _).1,
      mul_le_one₀ (bump_rng _).2 (bump_rng _).1 (bump_rng _).2⟩
  simp

theorem panel_cover (h : Stage H B) {i : Site} (hi : i ∈ panel H B) :
    i ∈ plane H B ∧ tag i ∈ inputs H B ∧ window (tag i) i = 1 := by
  obtain ⟨hh,hg⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  obtain ⟨ha',wa,h₁⟩ := cover_q h ha
  obtain ⟨hb',wb,h₂⟩ := cover_q h hb
  refine ⟨mem_product.mpr ⟨ha',hb'⟩,mem_product.mpr ⟨mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left _ (pos_q ha),Nat.le_floor hg⟩,mem_product.mpr ⟨wa,wb⟩⟩,?_⟩
  simp [tag,window,h₁,h₂]

theorem input_count (h : Stage H B) (hm : margin H B) :
    ((inputs H B).card:ℝ) ≤ logScale H ^ 604 := by
  have hl := h.room.pos
  simp only [inputs,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  have hh := Nat.floor_le (show 0 ≤ gate H by unfold gate; positivity)
  have hu := scale_count h hm
  apply (mul_le_mul hh (mul_self_le_mul_self (Nat.cast_nonneg _) hu) (by positivity)
    (by unfold gate;positivity)).trans
  rw [gate,show (600:ℝ) = ↑(600:ℕ) by norm_num,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem plane_count (h : Stage H B) : ((plane H B).card:ℝ) ≤ 4*H*V H B^2 := by
  have hh := oneV h
  simp only [plane,card_product,Nat.cast_pow,←sq,space,Nat.card_Icc,Nat.add_sub_cancel]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
    (show 0≤2*top H B by unfold top;positivity)) 2).trans
  rw [mul_pow,mul_assoc]
  have hx : top H B^2 ≤ H*V H B^2 := squareV h (by unfold top;positivity) le_rfl
  norm_num
  nlinarith

end MX82

