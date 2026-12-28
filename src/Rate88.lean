import Sort88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


open MX87 (loss87 charge87 pay87 Y87 rcost cutoff)
def g (H : ℕ) := exp (log (logScale H)/20)
def Z (H : ℕ) : ℕ := ⌈logScale H⌉₊
def cp := 48 * (exp 2 * (exp 4 * 22)) * 2
def cc := 22 * rcost 2080
def cm (r : ℕ) := (2 * MX72.Y)^r
def rowC (r : ℕ) := cm r * cp + lim r * cc
def cw (B : ℝ) := 2*(32*(|B|+550)*20/log 2)+1
def tagC (B : ℝ) (r : ℕ) := (Fintype.card (Equiv.Perm (Fin r)):ℝ)*MX75.logCost*cw B^6

theorem g_pos (H : ℕ) : 0 < g H := exp_pos _
variable (a₀ : MX53.Room H)
include a₀

theorem ll : 1 ≤ log (logScale H) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  have h₁ := log_le_log (by norm_num : (0:ℝ)<2*2)
    (by linarith [a₀.large] : 2*2 ≤ logScale H)
  rw [log_mul (by norm_num) (by norm_num)] at h₁
  linarith

theorem g1 : 1 ≤ g H := one_le_exp_iff.mpr (by linarith [ll a₀])
theorem g20 : g H ^ 20 = logScale H := by
  unfold g
  rw [←exp_nat_mul,show (↑(20:ℕ):ℝ)*(log (logScale H)/20) = log (logScale H) by push_cast;ring,
    exp_log a₀.pos]
omit a₀ in
theorem g2 (H : ℕ) : loss87 H = g H ^ 2 := by
  unfold loss87 g
  rw [←exp_nat_mul];congr 1;push_cast;ring
omit a₀ in
theorem glog (H : ℕ) : log (logScale H) ≤ 20*g H := by
  unfold g
  linarith [add_one_le_exp (log (logScale H)/20)]

theorem zrange : 1 < Z H ∧ 1 ≤ log (Z H) ∧ log H ≤ Z H ∧ 1+log (Z H) ≤ 22*g H := by
  have h₁ : logScale H ≤ (Z H:ℝ) := Nat.le_ceil _
  have h₂ := Nat.ceil_lt_add_one a₀.pos.le
  have h₃ : (1:ℝ) < Z H := by linarith [a₀.large]
  have h₄ : (Z H:ℝ) ≤ 2*logScale H := by unfold Z;linarith [a₀.oneL]
  have h₅ := log_le_log (by linarith : (0:ℝ)<Z H) h₄
  rw [log_mul (by norm_num) a₀.pos.ne'] at h₅
  exact ⟨by exact_mod_cast h₃,(ll a₀).trans (log_le_log a₀.pos h₁),a₀.lo.trans h₁,
    by linarith [glog H,g1 a₀,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem pay : pay87 H (Z H) ≤ cp*g H^3 := by
  have hz := (zrange a₀).2.2.2
  have hj : 0 ≤ 1 + log (Z H) := by linarith [(zrange a₀).2.1]
  have hv : loss87 H+1 ≤ 2*g H^2 := by
    rw [g2 H];linarith [one_le_pow₀ (g1 a₀) (n:=2)]
  have hp := g_pos H
  have hpay : 0 ≤ loss87 H + 1 := by unfold loss87;positivity
  unfold pay87 MX75.budgetPhi
  calc
    _ ≤ 48*(exp 2*(exp 4*(22*g H)))*(2*g H^2) := by gcongr
    _ = _ := by unfold cp;ring

theorem charge_bound : charge87 H ≤ cc*(H:ℝ)/logScale H^7 := by
  have hl := a₀.pos
  have hi := ll a₀
  have hy : 0 < cutoff H := exp_pos _
  have he : (Y87 H:ℝ) ≤ cutoff H := Nat.floor_le hy.le
  have hh : log (Y87 H) ≤ 10*logScale H := by
    by_cases h0 : Y87 H=0
    · rw [h0,Nat.cast_zero,log_zero];positivity
    have hv := log_le_log (by positivity) he
    rw [cutoff,log_exp] at hv
    exact hv.trans (div_le_self (by positivity) hi)
  have hp : 0 ≤ rcost 2080 := by unfold rcost;positivity
  unfold charge87
  push_cast
  calc
    _ ≤ 2*(H:ℝ)*(1/logScale H^8 * (rcost 2080*(11*logScale H))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith [a₀.oneL]) hp
    _ = _ := by unfold cc;field_simp <;> ring

theorem row_bound (hr : 4 ≤ r) :
    onePrice H (Z H) r ≤ rowC r * (H:ℝ)*g H^3/logScale H^4 := by
  have hl := a₀.pos
  have hp := g_pos H
  have hy : 0 < MX72.Y := by unfold MX72.Y MX53.B;positivity
  have hc : 0 ≤ cc := by unfold cc rcost;positivity
  have hcp : 0 ≤ cp := by unfold cp;positivity
  have hcm : 0 ≤ cm r := by unfold cm;positivity
  have hpay : 0 ≤ pay87 H (Z H) := by
    have : 0 ≤ log (Z H) := by linarith [(zrange a₀).2.1]
    unfold pay87 MX75.budgetPhi loss87;positivity
  have hv : MX87.mass87 H r ≤ cm r * (H:ℝ)/logScale H^4 := by
    unfold MX87.mass87 cm
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ a₀.oneL hr)
  have hm : charge87 H*loss87 H ≤ cc*(H:ℝ)/logScale H^4*g H^3 := by
    rw [g2 H]
    refine (mul_le_mul_of_nonneg_right (charge_bound a₀) (sq_nonneg _)).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ a₀.oneL (by decide : 4 ≤ 7))) (pow_le_pow_right₀ (g1 a₀)
      (by decide : 2 ≤ 3)) (by positivity) (by positivity)
  unfold onePrice
  rw [mul_assoc (lim r:ℝ)]
  refine (add_le_add (mul_le_mul hv (pay a₀) hpay (by positivity))
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (lim r)))).trans ?_
  apply le_of_eq;unfold rowC;ring

theorem tag_bound {m : ℕ} (hm : m ≤ 6) :
    (2*wide H B + 1)^m ≤ cw B^6*g H^6 := by
  have h2 := ln2
  have hg := g1 a₀
  have hv : wide H B ≤ 32*(|B|+550)*20/log 2 * g H := by
    rw [wide,div_mul_eq_mul_div,mul_assoc _ (20:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (glog H) (by positivity)) h2.le
  have hw : 1 ≤ 2*wide H B + 1 := by
    unfold wide
    have : 0 ≤ log (logScale H) := by linarith [ll a₀]
    have hh : 0 ≤ 32*(|B|+550)*log (logScale H)/log 2 := by positivity
    linarith
  rw [←mul_pow]
  apply (pow_le_pow_right₀ hw hm).trans
  apply pow_le_pow_left₀ (by linarith)
  unfold cw;linarith
omit a₀
def rate (H : ℕ) := (H:ℝ)/g H^50
def farC (r : ℕ) := MX87.constant + 5 * MX53.B^r
def totalC (B : ℝ) (r : ℕ) := farC (r+1) + tagC B (r+1)*rowC r

theorem far_bound (a : MX53.Room H) (r : ℕ) : farFee H r ≤ farC r*rate H := by
  have hl := g_pos H
  have hc : 0 ≤ MX87.constant := by
    have := MX75.lc
    unfold MX87.constant MX53.B
    positivity
  have hb := zero_lt_one.trans_le MX53.bp
  have div (n : ℕ) (h : 50 ≤ 20*n) : (H:ℝ)/logScale H^n ≤ rate H := by
    rw [←g20 a,←pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (g1 a) h)
  rw [farFee,farC,add_mul,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (div 10 (by decide)) hc)
    (mul_le_mul_of_nonneg_left (div 18 (by decide)) (by positivity))

theorem near_bound (e : Env H X t B) (bt : MX87.Brun87) (hr : 4 ≤ r)
    (hc : ((nearSet H (r+1) B).card:ℝ) ≤ MX75.logCost * logScale H * (cw B^6*g H^6)) :
    (∑ a ∈ remSet H (r+1) B, normQ (moduli H X B) (charge H X t a)) ≤
     tagC B (r+1)*rowC r*rate H := by
  obtain ⟨hz,hl,hm,_⟩ := zrange e.room
  have hp := g_pos H
  have ht := MX75.lc
  have hv := e.room.pos
  have hy : 0 < MX72.Y := by unfold MX72.Y MX53.B; positivity
  have hc' : 0 ≤ rowC r := by unfold rowC cm cp cc rcost;positivity
  have ht' : 0 ≤ tagC B (r+1) := by unfold tagC;positivity
  have hk : ((remSet H (r+1) B).card:ℝ) ≤ tagC B (r+1)*logScale H*g H^6 := by
    apply (Nat.cast_le.mpr (order_count H (r+1) B)).trans
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
    apply le_of_eq
    unfold tagC;ring
  apply (small e hr bt hz hl hm).trans
  apply (mul_le_mul_of_nonneg_left (row_bound e.room hr) (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ rowC r*H*g H^3/logScale H^4)).trans
  rw [←g20 e.room]
  calc
    _ = tagC B (r+1)*rowC r*((H:ℝ)/g H^51) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (g1 e.room) (by decide : 50 ≤ 51))) (by positivity)

theorem tag5 (e : Env H X t B) :
    ((nearSet H 5 B).card:ℝ) ≤ MX75.logCost * logScale H * (cw B^6*g H^6) := by
  apply (five e).trans
  exact mul_le_mul_of_nonneg_left (tag_bound e.room (by decide)) (mul_nonneg MX75.lc.le e.room.pos.le)

theorem tag6 (e : Env H X t B) :
    ((nearSet H 6 B).card:ℝ) ≤ MX75.logCost * logScale H * (cw B^6*g H^6) := by
  apply (six e).trans
  apply (tag_bound e.room (by decide)).trans
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (by unfold MX75.logCost;have := ln2;exact le_add_of_nonneg_left (by positivity)) e.room.oneL)
end MX88
