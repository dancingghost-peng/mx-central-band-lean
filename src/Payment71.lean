import Total71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

open MX65 (bill)
theorem bill_bound (a : Room H) (B : ℝ) :
    bill H B ≤ (2+2*|B|/log 2)*logScale H := by
  have h1 := a.oneL
  have hl := a.pos
  have hlog := log_nonneg h1
  have hu : log (logScale H) ≤ logScale H := by linarith [log_le_sub_one_of_pos hl]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [bill,abs_mul,abs_of_nonneg hlog,add_mul,div_mul_eq_mul_div,←mul_assoc]
  exact add_le_add (by linarith) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity)) h₂.le)

theorem payment (B : ℝ) :
    ∀ᶠ H : ℕ in atTop,
    cost * size H 10 ≤ (1:ℝ)*H/((logScale H)^2*saving H)/bill H B := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [MX53.room53,
    ht.eventually (eventually_ge_atTop (cost * (2+2*|B|/log 2)))] with H a h
  have hl := a.pos
  have hl1 := a.oneL
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hc := cpos
  have hs : 0 < saving H := by unfold saving;positivity
  have hs' : saving H ≤ logScale H :=
    (rpow_le_rpow_of_exponent_le hl1 (by norm_num : (1/10:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hb : 0 < bill H B := by unfold bill;positivity
  have hb' := bill_bound a B
  have h' : cost * (2+2*|B|/log 2) ≤ logScale H := h.trans a.lo
  have he : cost * bill H B * (logScale H^2 * saving H) ≤ logScale H^10 := by
    calc
      _ ≤ cost * ((2+2*|B|/log 2)*logScale H) * (logScale H^2 * logScale H) := by gcongr
      _ = cost * (2+2*|B|/log 2) * logScale H^4 := by ring
      _ ≤ logScale H * logScale H^4 := by gcongr
      _ = logScale H^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hl1 (by decide)
  rw [size,one_mul,←mul_div_assoc,←div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H))
  exact le_of_eq (by ring)

theorem paid71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |MX65.charge H X t 3 q - ‖part H X t q (others H)‖|) ≤
        1 * H / (logScale H ^ 2 * saving H) / bill H B := by
  filter_upwards [remainder71 base arith refs ls sw B,payment B] with H h hp
  intro X t d hx hu ht hb
  simp only [MX65.charge,if_true]
  exact (h hx hu ht hb).trans hp
end MX71
