import Env76
import Ratio76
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

theorem Env.ew (e : Env H B) : exp 4 ≤ G76 := by
  unfold G76;exact le_add_of_nonneg_left (by positivity)

theorem Env.factor (e : Env H B) {r : ℝ} (hr : 0 ≤ r) :
    U H (exp 4 * (1+log (fl (logScale H^r)))) 0 (r+2*slack76) := by
  have hp := e.room.pos
  have hs := Real.one_le_rpow e.room.oneL hr
  have hn : (1:ℝ) ≤ fl (logScale H^r) := by
    exact_mod_cast (Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith : 0 ≤ logScale H^r)) :
      0 < fl (logScale H^r))
  have ha : U H (log (fl (logScale H^r))) 0 r := by
    refine ⟨e.room,log_nonneg hn,?_⟩
    rw [Real.rpow_zero,one_mul]
    exact (log_le_iff_le_exp (by linarith)).mpr (smallfl _)
  have ho : U H 1 0 0 := ⟨e.room,zero_le_one,by simp⟩
  exact ((e.c (exp_pos _).le e.ew).mul (ho.add ha e.two rfl hr le_rfl)).relax
    (by norm_num) (by linarith)

theorem Env.scale (e : Env H B) : logScale H ≤ logScale H^(10:ℝ) :=
  (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le e.room.oneL (by norm_num))

theorem Env.prime (e : Env H B) (hx : H ≤ X) (hu : X < 2*H)
    {r s : ℝ} (hr : 1/1000000 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    U H (MX75.eCost X (fl (logScale H^r)) (fl (logScale H^s)) (k0 (logScale H)))
      0 (r-s+4*slack76) := by
  have h := e.room
  have hp := h.pos
  have hy := (e.scale.trans e.ybig).trans (Nat.cast_le.mpr
    (mono_fl (Real.rpow_le_rpow_of_exponent_le h.oneL hr)))
  have he : log X ≤ logScale H :=
    log_le_log (by exact_mod_cast (show 0<X by have := h.big;omega)) (by exact_mod_cast hu.le)
  have hd : exp (2*log X / (fl (logScale H^r):ℝ)) ≤ G76 := by
    apply le_trans _ e.ew
    rw [exp_le_exp,div_le_iff₀ (hp.trans_le hy)]
    linarith
  have hn : logScale H^s ≤ log ((fl (logScale H^s):ℝ)+1) := by
    have hh := sucfl (logScale H^s)
    push_cast at hh
    simpa only [log_exp] using log_le_log (exp_pos _) hh
  have ha := ((e.c (exp_pos _).le hd).mul (e.factor (by linarith : 0 ≤ r))).div hn
  have hb := ((e.factor hs).npow 2).div e.trunc
  exact (ha.add hb e.two (by norm_num) (le_refl _) (by norm_num [slack76];linarith)).relax
    (by norm_num) (by linarith)

theorem Env.xup (e : Env H B) (hu : X < 2*H) : U H (X:ℝ) 1 slack76 := by
  refine ⟨e.room,by positivity,?_⟩
  rw [Real.rpow_one,mul_comm]
  exact (show (X:ℝ) ≤ 2*H by exact_mod_cast hu.le).trans
    (mul_le_mul_of_nonneg_right e.two (Nat.cast_nonneg _))

theorem Env.logplus (e : Env H B) (hu : X < 2*H) :
    U H (1+log X) 0 (1+slack76) := by
  have h : 0 ≤ log X := by
    by_cases hx : X = 0
    · simp [hx]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have he : log X ≤ logScale H := by
    by_cases hx : X = 0
    · simpa [hx] using e.room.pos.le
    exact log_le_log (by exact_mod_cast (show 0<X by omega)) (by exact_mod_cast hu.le)
  have hh : U H (log X) 0 1 := ⟨e.room,h,by simpa using he⟩
  have ho : U H 1 0 0 := ⟨e.room,zero_le_one,by simp⟩
  exact ho.add hh e.two rfl zero_le_one le_rfl

theorem Env.damageU (e : Env H B) (hu : X < 2*H) :
    U H (damage (fl (s0 (logScale H))) X) 1 (-29/10) := by
  have hd := e.c (by unfold MX53.B;positivity : 0 ≤ MX53.B^3)
    (by unfold MX53.B G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  have he := e.c (exp_pos 4).le (by unfold G76;exact le_add_of_nonneg_left (by positivity))
  have hh := e.xup hu
  have hl := e.logplus hu
  have hc := (hl.mul (hh.div e.ybig)).mul (hh.mul ((he.mul hl).npow 3))
  rw [damage,Real.sqrt_eq_rpow]
  exact (hd.mul (hc.pow (1/2) (by norm_num))).relax (by norm_num) (by norm_num [slack76])

theorem Env.phi (e : Env H B) :
    U H (MX75.budgetPhi (fl (s0 (logScale H)))) 0 (1/10000) := by
  have ht := e.c (exp_pos 2).le ((exp_le_exp.mpr (by norm_num : (2:ℝ) ≤ 4)).trans e.ew)
  exact (ht.mul (e.factor (by norm_num : (0:ℝ) ≤ 1/1000000))).relax
    (by norm_num) (by norm_num [slack76])

theorem Env.tail (e : Env H B) (n : ℕ) :
    U H (32*MX53.B^2*MX55.size H n) 1 (slack76+(0-n)) := by
  have ht := e.c (by unfold MX53.B;positivity : 0 ≤ 32*MX53.B^2)
    (by unfold MX53.B G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num)
  exact (ht.mul (sizeU e.room n)).relax (by norm_num) le_rfl

theorem Env.pa (e : Env H B) (hx : H ≤ X) (hu : X < 2*H) (hm : 2*(2*l) ≤ H) (hp : 0<l) :
    U H (priceA H X l (2*l) (fl (s0 (logScale H))) (fl (a0 (logScale H))) (k0 (logScale H))
      (fl (s0 (logScale H))) B) 1 (-239/100) := by
  have hr := e.c (x₁:=(↑(2*H/l:ℕ):ℝ)/(↑(H/(2*(2*l)):ℕ):ℝ)) (by positivity) ((vrat hm hp).trans
    (by unfold G76;apply le_add_of_le_of_nonneg _ (exp_pos _).le;apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 100 ≤ 2000));norm_num))
  have he := e.prime hx hu (le_refl _) (by norm_num : (0:ℝ) ≤ 4/10) (by norm_num)
  have hh := e.czero.mul ((e.phi.mul hr).mul he)
  exact (hh.add (e.tail 7) e.two (by norm_num) le_rfl (by norm_num [slack76])).relax
    (by norm_num) (by norm_num [slack76])

end MX76
