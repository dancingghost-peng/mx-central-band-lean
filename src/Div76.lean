import Frame76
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

theorem top_shift (h : Frame H B L D) (hl : exp (L/2-D) ≤ (l:ℝ)) :
    ((↑(2*H/l:ℕ)):ℝ) ≤ exp (L/2+3*D) := by
  have hp : (0:ℝ) < l := (exp_pos _).trans_le hl
  have he : (↑(2*H/l:ℕ):ℝ)*l ≤ 2*(H:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*H) l
  have ht : 2*(H:ℝ) = exp L := by
    rw [←h.eqn,logScale,exp_log (by have := h.hp;positivity)]
  apply le_of_mul_le_mul_right _ hp
  apply he.trans
  rw [ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
  rw [←exp_add,exp_le_exp];linarith [h.pos]

theorem low_shift (h : Frame H B L D) (hu : (u:ℝ) ≤ exp (L/2+D)) (hp : 0<u) :
    exp (L/2-4*D) ≤ (↑(H/(2*u):ℕ):ℝ) := by
  have hw : 2*(u:ℝ) * (2*exp (L/2-4*D)) ≤ H := by
    have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (mul_le_mul (mul_le_mul ht hu (by positivity) (exp_pos _).le)
      (mul_le_mul_of_nonneg_right ht (exp_pos _).le) (by positivity) (by positivity)).trans
    rw [←exp_add,←exp_add,←exp_add]
    exact (exp_le_exp.mpr (by linarith [h.Hlog,h.pos] :
      1+(L/2+D)+(1+(L/2-4*D)) ≤ log H)).trans_eq (exp_log h.hp)
  have hh : (H:ℝ) < 2*(u:ℝ)*((↑(H/(2*u):ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ H (by positivity : 0<2*u)
  have he := lt_of_mul_lt_mul_left (hw.trans_lt hh) (by positivity : 0 ≤ 2*(u:ℝ))
  linarith [one_le_exp_iff.mpr (by linarith [h.le,h.size] : 0 ≤ L/2-4*D)]

theorem powerfl {a b : ℝ} (he : (↑(2*k:ℕ):ℝ)*a ≤ b) :
    (↑((fl a)^(2*k):ℕ):ℝ) ≤ exp b := by
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (smallfl a) (2*k)).trans
  rw [←exp_nat_mul,exp_le_exp];exact he

theorem ceiling (h : Frame H B L D) : 2*H ≤ (fl (12/1000*L)+1)^84 := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (sucfl _) 84)
  rw [←exp_nat_mul,←log_le_iff_le_exp (by have := h.hp;positivity)]
  change logScale H ≤ _
  rw [h.eqn]
  norm_num
  linarith [h.le]

end MX76
