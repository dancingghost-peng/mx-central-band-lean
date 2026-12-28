import Discount76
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

theorem Env.pb (e : Env H B) (hx : H ≤ X) (hu : X < 2*H) :
    U H (price16 H X (fl (s0 (logScale H))) (fl (b0 (logScale H))) (fl (c0 (logScale H)))
      (k0 (logScale H)) 84 B) 1 (-227/100) := by
  have he := e.prime hx hu (by norm_num : (1/1000000:ℝ) ≤ 5/10)
    (by norm_num : (0:ℝ) ≤ 95/100) (by norm_num)
  have hh := e.czero.mul he
  have hp := (hh.add (e.tail 38) e.two (by norm_num) le_rfl (by norm_num [slack76])).relax
    (γ:=1) (δ:=-2449/1000) (by norm_num) (by norm_num [slack76])
  have hc := e.c (by positivity : 0 ≤ ((2:ℝ)^84)^16) (by
    unfold G76
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide))
  have hd := e.c (by unfold MX53.B;positivity : 0 ≤ MX53.B^3)
    (by unfold MX53.B G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  have hf := e.factor (by norm_num : (0:ℝ) ≤ 1/1000000)
  have hr := hc.mul (hd.mul ((e.xup hu).mul (hf.npow 65535)))
  exact (((hp.npow 15).mul hr).pow (1/16) (by norm_num)).relax
    (by norm_num) (by norm_num [slack76])

theorem Env.tc (e : Env H B) (hm : 2*(2*l) ≤ H) (hp : 0<l) :
    U H (taxCost H l (2*l) (fl (s0 (logScale H))) 84 (fl (s0 (logScale H))) B) 1 (-29/10) := by
  have hl : (0:ℝ) < l := by exact_mod_cast hp
  have hh := e.room.big
  have hw := e.logplus (by omega : 2*l<2*H)
  have hd := e.c (by positivity : (0:ℝ) ≤ 64) (by
    unfold G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  have hc := e.c (by positivity : (0:ℝ) ≤ 2*2^84) (by
    unfold G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  have hf := e.factor (by norm_num : (0:ℝ) ≤ 1/1000000)
  have ht := (hd.mul (hf.mul hc)).div (Real.rpow_one (logScale H)).le
  have ha := hw.mul ((e.c (by norm_num) twoG).div e.ybig)
  have hb := (ht.add ha e.two (by norm_num) le_rfl (by norm_num [slack76])).mul e.phi
  convert ((e.czero.mul hb).relax (γ:=1) (δ:=-29/10) (by norm_num) (by norm_num [slack76])) using 1
  unfold taxCost clearBill loss
  simp only [Nat.cast_mul,Nat.cast_ofNat,s0]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  <;> ring

end MX76
