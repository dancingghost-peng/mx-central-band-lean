import Spread77
import Free77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

def freeCost (H X t : ℕ) (e : Ax) (Q : Finset ℕ) (c : ℕ → ℝ) (l u : Four → ℕ) :=
  ∑ q ∈ Q, |∑ b ∈ J H X t e, ∑ v ∈ Ioc (l b) (u b),
    polynomial c (d0 H) v * residue X q (Four.prod b * v)|

theorem freeCost_le (hs : Q ⊆ moduli H X B) (t : ℕ) (e : Ax) (c : ℕ → ℝ)
    (hc : ∀ d, |c d| ≤ 1) (l u : Four → ℕ) :
    freeCost H X t e Q c l u ≤ (Q.card:ℝ)*((J H X t e).card * (2*(d0 H:ℝ))) := by
  rw [freeCost,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro q hq
  have hp := MX48.moduli_gt H X B q (hs hq)
  rw [←nsmul_eq_mul,←sum_const]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro b _
  exact free (by omega) (mem_filter.mp (hs hq)).2.2.1 _ _ _ _ _ hc

theorem free_table (B A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {e : Ax} {x : Four}
    {Q : Finset ℕ}, Q ⊆ moduli H X B → t ≤ H/2 → x ∈ active55 H t e →
    MX72.Far H (breadth H) x.v → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) → ∀ l u : Four → ℕ,
    freeCost H X t e Q c l u ≤ H / logScale H^A := by
  filter_upwards [MX53.room53,room_long B (A+1),
    MX76.grow76.eventually (eventually_ge_atTop (16*MX53.B))]
    with H h hl hh
  intro X t e x Q hs ht hx hf c hc l u
  have hp := h.pos
  have hq := (Nat.cast_le.mpr (card_le_card hs)).trans (howmany h X B)
  have he := hl x.v hf
  rw [Real.rpow_add hp,Real.rpow_one] at he
  have hw := sizeJ h ht X hx
  apply (freeCost_le hs t e c hc l u).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 2 * (↑(J H X t e).card:ℝ) *
        ((Q.card:ℝ) * d0 H * (logScale H^A * logScale H)) := by ring
    _ ≤ 2 * (↑(J H X t e).card:ℝ) * x.v :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) (by positivity)).trans he)
        (by positivity)
    _ ≤ (H:ℝ)*logScale H := by linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H)]
end MX77
