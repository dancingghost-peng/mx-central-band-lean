import Choice76
import Rate76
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

variable {x₁ x₂ α β γ δ ε : ℝ}

def G76 : ℝ := 2^2000 + exp 4
structure Env (H : ℕ) (B : ℝ) : Prop where
  room : MX53.Room H
  llog : 1 ≤ log (logScale H)
  const : G76 ≤ logScale H^slack76
  bill : MX65.bill H (|B|+430) ≤ logScale H^slack76
  full : MX65.bill H B ≤ logScale H^slack76
  tiny : 11*log (logScale H) ≤ s0 (logScale H)
  trunc : logScale H^(10:ℝ) ≤ (2:ℝ)^(2*k0 (logScale H)+1)

theorem cheap (B : ℝ) : ∀ᶠ H : ℕ in atTop, MX65.bill H B ≤ logScale H^slack76 := by
  filter_upwards [grow76.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    grow76.eventually (exceed (by norm_num [slack76] : 0 < slack76) (2+2*|B|/log 2))]
    with H h he
  change 1 ≤ log (logScale H) at h
  apply le_trans _ he
  rw [MX65.bill,abs_mul,abs_of_nonneg (by linarith : 0 ≤ log (logScale H)),add_mul,
    div_mul_eq_mul_div]
  rw [←mul_assoc (2:ℝ) |B|]
  linarith

theorem environs (B : ℝ) : ∀ᶠ H : ℕ in atTop, Env H B := by
  filter_upwards [MX53.room53,cheap B,cheap (|B|+430),
    grow76.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    grow76.eventually ((tendsto_rpow_atTop (by norm_num [slack76] : 0 < slack76)).eventually
      (eventually_ge_atTop G76)),
    grow76.eventually (exceed (by norm_num : (0:ℝ)<1/1000000) 11),
    grow76.eventually (exceed (by norm_num : (0:ℝ)<2/100) 100)] with H h hf hb he hc ht hk
  change 1 ≤ log (logScale H) at he
  refine ⟨h,he,hc,hb,hf,ht,?_⟩
  have hp := h.pos
  rw [←log_le_log_iff (by positivity) (by positivity),Real.log_rpow hp,Real.log_pow]
  push_cast
  have hl : logScale H^(2/100:ℝ) < (k0 (logScale H):ℝ)+1 := Nat.lt_floor_add_one _
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (by positivity : 0 ≤ (2:ℝ)*k0 (logScale H)+1)]

theorem Env.c (e : Env H B) (ha : 0 ≤ x₁) (hb : x₁ ≤ G76) : U H x₁ 0 slack76 :=
  ⟨e.room,ha,by rw [Real.rpow_zero,one_mul];exact hb.trans e.const⟩

theorem twoG : 2 ≤ G76 := by unfold G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num
theorem Env.two (e : Env H B) : 2 ≤ logScale H^slack76 := twoG.trans e.const

theorem Env.ybig (e : Env H B) : logScale H^(10:ℝ) ≤ (fl (s0 (logScale H)):ℝ) := by
  have he := e.llog
  have ht := e.tiny
  apply le_trans _ (largefl (by linarith : 0 ≤ s0 (logScale H)))
  rw [Real.rpow_def_of_pos e.room.pos,exp_le_exp]
  linarith

theorem Env.czero (e : Env H B) : U H (MX72.C0 H B) 1 (-19999/10000) := by
  have hb : U H (MX65.bill H (|B|+430)) 0 slack76 :=
    ⟨e.room,by unfold MX65.bill;positivity,by simpa only [Real.rpow_zero,one_mul] using e.bill⟩
  have hc := e.c (by unfold MX72.Y MX53.B;positivity : 0 ≤ 2*MX72.Y^2)
    (by unfold MX72.Y MX53.B G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  have hd := e.c (by unfold MX53.B;positivity : 0 ≤ MX53.B^3)
    (by unfold MX53.B G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  rw [MX72.C0,mul_div_assoc]
  exact ((hb.mul (hc.mul (sizeU e.room 2))).mul hd).relax (by norm_num) (by norm_num [slack76])

end MX76
