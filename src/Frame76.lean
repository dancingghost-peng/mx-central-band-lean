import Test76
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

variable {L D s A E F : ℝ}
structure Frame (H : ℕ) (B L D : ℝ) : Prop where
  room : MX53.Room H
  eqn : logScale H = L
  le : 512 ≤ L
  Hlog : L-1 ≤ log H
  hL : log H ≤ L
  pos : 1 ≤ D
  cost : (|B|+430)*log L + 2 ≤ D
  d128 : 128*log L ≤ D
  d64 : 64*log L + 1 ≤ D
  size : 10*D ≤ 12/1000*L
  nn : (|B| * log L) + 1 ≤ D

theorem framed (h : MX53.Room H) (eq : logScale H = L) (g : Suitable L B s A E F k) :
    Frame H B L (guard L B) := by
  have hx : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by have:=h.big;omega)
  have hh := eq
  rw [logScale,log_mul (by norm_num) hx.ne'] at hh
  have he := g.large
  have hi := mul_nonneg (abs_nonneg B) (by linarith : 0 ≤ log L)
  have hc := g.tiny.trans (g.sa.trans (g.ab.trans (g.bc.trans g.cap)))
  refine ⟨h,eq,by rw [←eq];exact h.large,by linarith [log_two_lt_d9],
    by rw [←eq];exact h.lo,?_,?_,?_,?_,hc,?_⟩ <;> unfold guard <;> linarith

theorem Frame.hp (h : Frame H B L D) : 0 < (H:ℝ) := by
  exact_mod_cast (show 0 < H by have:=h.room.big;omega)
theorem Frame.floor (h : Frame H B L D) : exp (L/2-D) ≤ MX74.floorSide H B := by
  rw [MX74.floorSide,h.eqn,le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  have he : (4:ℝ) ≤ exp 2 := by
    have he := add_one_le_exp 1
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [h.cost]
theorem Frame.power (h : Frame H B L D) : logScale H ^128 ≤ exp D := by
  rw [←log_le_iff_le_exp (pow_pos h.room.pos _),log_pow,h.eqn]
  norm_num
  exact h.d128
theorem Frame.below (h : Frame H B L D) (he : (u:ℝ) ≤ exp (L*3/4)) : u ≤ H := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply he.trans
  exact (exp_le_exp.mpr (by linarith [h.Hlog,h.le] : L*3/4 ≤ log H)).trans_eq (exp_log h.hp)
theorem Frame.wall (h : Frame H B L D) :
    2*(H:ℝ)^(46/100:ℝ)*fl (12/1000*L) ≤ exp (L/2-4*D) := by
  rw [Real.rpow_def_of_pos h.hp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) (exp_pos _).le) (smallfl _) (by positivity) (by positivity)).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith [h.hL,h.le,h.size]

theorem Frame.band (h : Frame H B L D) (hA : 10*D ≤ A) (hm : A ≤ 12/1000*L)
    (hl : exp (L/2-4*D) ≤ (l:ℝ)) (hu : (u:ℝ) ≤ exp (L/2+3*D+A/4)) :
    MX75.Band H l u (fl A+1) (fl (12/1000*L)) B := by
  have hp := h.pos
  have hd := h.size
  have hh := h.le
  refine MX75.band_of h.room (Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith)))
    (h.below (hu.trans (exp_le_exp.mpr (by linarith)))) ?_ ?_ (h.wall.trans hl) ?_
  · apply (smallfl _).trans
    rw [Real.rpow_def_of_pos h.hp,exp_le_exp]
    linarith [h.Hlog]
  · apply le_trans _ (sucfl A)
    rw [←log_le_iff_le_exp (by have:=h.room.pos; positivity),log_mul (by norm_num)
      (pow_pos h.room.pos _).ne',log_pow,h.eqn]
    norm_num
    linarith [log_two_lt_d9,h.d64]
  · apply (mul_le_mul hu h.power (by positivity) (exp_pos _).le).trans
    apply le_trans _ (mul_le_mul h.floor (sucfl A) (exp_pos _).le
      ((exp_pos _).le.trans h.floor))
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith

end MX76
