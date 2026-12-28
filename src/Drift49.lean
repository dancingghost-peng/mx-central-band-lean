import Bounds49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real

structure Small (H : ℕ) (B : ℝ) : Prop where
  big : 4 ≤ H
  tiny : log 2 ≤ ε*log H
  loss : 20*log (logScale H) ≤ ε*log H
  thin : B*log (logScale H) ≤ ε*log H

theorem small (B : ℝ) : ∀ᶠ H : ℕ in atTop, Small H B := by
  have ha : 0 < ε := by unfold ε; norm_num
  have ht : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [plateau_margin (max B 20) ha,ht.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 4] with H hm hl hh
  have h₀ : 0 < (H:ℝ) := by positivity
  have h₁ := log_pos (by norm_num : (1:ℝ)<2)
  have h₂ := log_nonneg hl
  have h₃ := mul_le_mul_of_nonneg_right (le_max_left B 20) h₂
  have h₄ := mul_le_mul_of_nonneg_right (le_max_right B 20) h₂
  have h₅ : logScale H - log 4 = log H - log 2 := by
    rw [logScale,log_mul (by norm_num) h₀.ne',show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  have hu := hm.2
  rw [h₅,show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hu
  exact ⟨hh,by nlinarith,by nlinarith,by nlinarith⟩

variable {H i d : ℕ} {B : ℝ}
namespace Small
variable (s : Small H B)
include s
theorem bigR : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := s.big; omega)
theorem tinyR : logb H 2 ≤ ε := (div_le_iff₀ (log_pos s.bigR)).mpr s.tiny
theorem qlog {Q : Finset ℕ} (hm : ∀ q ∈ Q, Thin H B q) (hq : ∀ q ∈ Q, 1 < q)
    (hd : d ∈ bands Q) :
    1/2-2*ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*ε := by
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hd
  have hl := hm q hq'
  have hp := hq q hq'
  let j := (Qs (Nat.log 2 q)).n
  have hj : 0 < j := (Qs _).pos
  have hg : j ≤ q := Nat.pow_log_le_self _ (by omega)
  have hh : q < 2*j := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    rw [pow_succ'] at ht; exact ht
  have h₁ : log j ≤ log q := log_le_log (by positivity) (by exact_mod_cast hg)
  have h₂ : log q ≤ log 2+log j := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    exact_mod_cast hh.le
  have hh' := s.bigR
  unfold Thin at hl
  rw [abs_le,logScale] at hl
  have ht : log (2*(H:ℝ)) = log 2+log H := log_mul (by norm_num) (by positivity)
  change 1/2-2*ε ≤ log j/log H ∧ log j/log H ≤ 1/2+2*ε
  have hv : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hu := s.thin
  unfold logScale at hu
  rw [le_div_iff₀ (log_pos hh'),div_le_iff₀ (log_pos hh')]
  constructor <;> linarith [s.tiny]

theorem mass {x : ℕ} (hx : Labels.lower H < x) (hu : x ≤ H/2) :
    1-ε ≤ logb H x ∧ logb H x ≤ 1 := by
  have hh := s.bigR
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have ht : 0 < logScale H := log_pos (by linarith : (1:ℝ)<2*H)
  have h₁ : (H:ℝ)/(logScale H)^20 < x := Nat.lt_of_floor_lt hx
  have h₂ := log_le_log (by positivity) h₁.le
  rw [log_div (by positivity) (by positivity),log_pow] at h₂
  have h₃ : log x ≤ log H := log_le_log hp (by exact_mod_cast (show x ≤ H by omega))
  rw [logb,le_div_iff₀ (log_pos hh),div_le_iff₀ (log_pos hh)]
  push_cast at h₂
  constructor <;> linarith [s.loss]

theorem drift {x : Four} {l a : ℕ} (hx : Labels.lower H < x.prod) (hu : x.prod ≤ H/2)
    (hl : 0 < l) (ha : l ≤ a) (hb : a < 2*l) (hz : 0 ≤ slope x a) (hz' : slope x a ≤ 1) :
    slope x a-2*ε ≤ logb H l ∧ logb H l ≤ slope x a := by
  have hh := s.bigR
  have he := log_pos hh
  obtain ⟨hp,hq⟩ := s.mass hx hu
  have hr : 0 < logb H x.prod := by unfold ε at hp; linarith
  have hpos : 0 < log x.prod := by
    unfold logb at hr
    rw [lt_div_iff₀ he] at hr
    linarith
  have h₁ : logb H l ≤ logb H a := logb_le_logb_of_le hh (by positivity) (by exact_mod_cast ha)
  have h₂ : logb H a ≤ logb H 2+logb H l := by
    rw [← logb_mul (by norm_num) (by positivity)]
    have : 0 < a := by omega
    apply logb_le_logb_of_le hh (by positivity)
    exact_mod_cast hb.le
  have heq : logb H a = slope x a*logb H x.prod := by
    unfold MX48.slope logb
    field_simp
  constructor
  · nlinarith [s.tinyR,mul_le_mul_of_nonneg_left hp hz,show 0 < ε by unfold ε; norm_num]
  · nlinarith [mul_le_mul_of_nonneg_left hq hz]
end Small
end MX49
