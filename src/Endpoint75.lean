import Final75
import Position75
import Phi75
import PrimePrice75
import Ends75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

open MX73 (goodV)
variable {z : ℕ}
theorem ok (X Y W : ℕ) : ∀ p ∈ chosen X Y W, p.Prime ∧ p ≤ W ∧ ¬p ∣ X := by
  intro p h
  obtain ⟨hh,hx⟩ := mem_filter.mp h
  exact ⟨(ip hh).1,(ip hh).2.2,hx⟩

theorem alpha75 (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z W k Y z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 0 < l →
    1 < Y → 1 ≤ log Y → Y ≤ W → W < R →
    1 < z → 1 ≤ log z → log H ≤ z →
    Band H l (u*W^(2*k)) R Z B → (W:ℝ) ≤ MX48.cut H → ∀ Q : Finset ℕ,
    (∑ e ∈ centralTags H B, MX72.count H X t e (chosen X Y W) Q (goodV X l u R Z)) ≤
      MX72.C0 H B * (budgetPhi z * ((u:ℝ)/l) * eCost X Y W k) +
        32*MX53.B^2*size H 7 := by
  filter_upwards [MX53.room53,final75 w ls sw] with H h ha
  intro X t l u R Z W k Y z B hx hu ht hf hy hl hw hr hz hj hm g hcut Q
  have hp := h.big
  have hp' : 0 < X := by omega
  have hw' : 1 ≤ W := by omega
  have hh : 0 ≤ log W := log_nonneg (by exact_mod_cast hw')
  have hn : 0 ≤ eCost X Y W k := by
    have hd := log_nonneg (by simp : (1:ℝ) ≤ (W:ℝ)+1)
    have hi : 0 ≤ log Y := by linarith
    unfold eCost ratioCost truncCost;positivity
  have hu' : u ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos hw' (2*k))).trans g.len
  apply (ha hx hu ht hf hw' hr g hcut (ok X Y W) Q).trans
  apply add_le_add_left
  apply (main_le hp' hy hl hw H B (goodV X l u R Z) k).trans
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (phi_sum hz hj hm hf hu' (filter_subset _ _)) hn)
  have := MX53.bp
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  unfold MX72.C0 MX65.bill;positivity

theorem beta75 (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t W k Y : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 1 < Y → 1 ≤ log Y → Y ≤ W → W^(2*k) ≤ H →
    (↑(W^(2*k):ℕ):ℝ)*logScale H^128 ≤ floorSide H B → (W:ℝ) ≤ MX48.cut H →
    positions H X t B (chosen X Y W) ≤
      MX72.C0 H B * eCost X Y W k + 32*MX53.B^2*size H 38 := by
  filter_upwards [MX53.room53,position75 ls sw] with H h hb
  intro X t W k Y B hx hu ht hy hl hw hlen hf hcut
  have hp := h.big
  apply (hb hx hu ht (by omega : 1 ≤ W) hlen hf hcut (ok X Y W)).trans
  apply add_le_add_left
  simpa using main_le (by omega : 0 < X) hy hl hw H B {1} k

end MX75
