import CS79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def curve (H M : ℕ) := fun m : ℕ => win H M m
def cross (H X M : ℕ) (P Q : Finset ℕ) (c : ℕ → ℝ) :=
  rest X (pad M) P Q c (gate H) (curve H M)

theorem focused (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H)
    (w : Window H X (pad M) N P Q) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : goodF f) (hl : M ≤ t) (hz : ∀ m ∈ Icc 1 t, f m ≠ 0 → m ≤ M ∧ win H M m = 1)
    (hG : 1 ≤ gate H) (hN : gate H ≤ N) :
    money X t P Q f ^2 ≤ 2 * normF (pad M) f * cross H X M P Q (signQ X t P f)
      + (H/logScale H^(250:ℝ))^2 := by
  have hr (m : ℕ) : 0 ≤ curve H M m ∧ curve H M m ≤ 1 := win_rng .. 
  have hh := erase w (fun q _ => sign_unit X t P f q) hp
    (by have := e.room.big;omega) (by linarith : 0 < gate H) hN (curve H M) hr
  apply (square hl (v:=curve H M) hz hr X P Q).trans
  apply (mul_le_mul_of_nonneg_left hh (norm_nn (pad M) f)).trans
  rw [mul_add,←mul_assoc,mul_comm (normF _ _) 2,cross]
  exact add_le_add le_rfl (actual_price e hx hu w hf)

theorem gain (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H)
    (w : Window H X (pad M) N P Q) (hp : ∀ p ∈ P, Nat.Prime p)
    (hf : goodF f) (hl : M ≤ t) (hz : ∀ m ∈ Icc 1 t, f m ≠ 0 → m ≤ M ∧ win H M m = 1)
    (hG : 1 ≤ gate H) (hN : gate H ≤ N)
    (h : cross H X M P Q (signQ X t P f) ≤ (H:ℝ)*N/logScale H^(310:ℝ)) :
    money X t P Q f ≤ H/logScale H^(147:ℝ) := by
  have hi := focused e hx hu w hp hf hl hz hG hN
  have hp' := e.room.pos
  have hb := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nn (pad M) f))
  have hd := (scaleF e w hf).le
  rw [Real.rpow_one] at hd
  have h1 : 2 * normF (pad M) f * (H*N/logScale H^(310:ℝ)) ≤
      2*((H:ℝ)^2 / logScale H^(305:ℝ)) := by
    rw [show (310:ℝ) = 305+5 by norm_num,Real.rpow_add hp',←mul_div_assoc,
      div_le_iff₀ (by positivity)]
    rw [mul_assoc (2:ℝ) ((H:ℝ)^2 / _) _,←mul_assoc ((H:ℝ)^2 / _),
      div_mul_cancel₀ _ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg H)]
  have hm : (H/logScale H^(250:ℝ))^2 ≤ H^2 / logScale H^(305:ℝ) := by
    rw [div_pow,←Real.rpow_mul_natCast hp'.le]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le e.room.oneL (by norm_num))
  have h3 : 3 * ((H:ℝ)^2 / logScale H^(305:ℝ)) ≤ (H/logScale H^(147:ℝ))^2 := by
    rw [div_pow,←Real.rpow_mul_natCast hp'.le,
      show (305:ℝ)=147*(↑(2:ℕ):ℝ)+11 by norm_num,Real.rpow_add hp',←div_div,←mul_div_assoc,
      div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left ((show (3:ℝ) ≤ logScale H by linarith [e.room.large]).trans
      (Real.self_le_rpow_of_one_le e.room.oneL (by norm_num))) (by positivity)
  exact le_of_sq_le_sq (by linarith only [hi,hb,h1,hm,h3]) (by positivity)

end MX79

