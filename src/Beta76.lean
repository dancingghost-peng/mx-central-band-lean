import Pool76
import Holder76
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

variable {y : ℕ}
def readCost (X Y r : ℕ) := ((2:ℝ)^r)^16 * (MX53.B^3 * (X*(exp 4 * (1+log Y))^65535))

theorem lift (a : MX53.Room H) (ht : t ≤ H/2) (hx : t < X)
    (hs : S ⊆ pool H X t B) (hy : 1 < Y) (hz : 0 < Z) (hu : X ≤ (Z+1)^r)
    (ha : ∀ q ∈ Q, clean Y Z q) :
    bill S X Q ^ 16 ≤ (S.card:ℝ)^15 * readCost X Y r := by
  apply (holder S (fun x => ((reads Q (X-x.prod)).card:ℝ)) 4).trans
  change (S.card:ℝ)^15 * _ ≤ _
  unfold readCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pool_moment a ht hx hs hy)
    (by positivity : 0 ≤ ((2:ℝ)^r)^16))
  rw [mul_sum]
  apply sum_le_sum
  intro x hm
  have hp : 0 < X-x.prod := Nat.sub_pos_of_lt ((pool_mem (hs hm)).2.1.trans_lt hx)
  have hh := nreads hz hp ((Nat.sub_le ..).trans hu) ha
  rw [mul_comm] at hh
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh 16

def priceB (H X y W k : ℕ) (B : ℝ) :=
  MX72.C0 H B * MX75.eCost X y W k + 32*MX53.B^2*MX55.size H 38

theorem read_nn (X Y r : ℕ) : 0 ≤ readCost X Y r := by
  have := MX53.bp
  unfold readCost;positivity

theorem beta76 (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t W k y Y Z r : ℕ} {B : ℝ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → 1 < y → 1 ≤ log y → y ≤ W → W^(2*k) ≤ H →
    (↑(W^(2*k):ℕ):ℝ)*logScale H^128 ≤ MX74.floorSide H B → (W:ℝ) ≤ MX48.cut H →
    1 < Y → 0 < Z → X ≤ (Z+1)^r → (∀ q ∈ Q, clean Y Z q) →
    bill (good H X t B (MX75.chosen X y W)) X Q ^16 ≤
      priceB H X y W k B ^15 * readCost X Y r := by
  filter_upwards [MX53.room53,MX75.beta75 ls sw] with H h hb
  intro X t W k y Y Z r B Q hx hu ht hp hl hw hv hf hc hy hz hr ha
  have hh := h.big
  have hs : good H X t B (MX75.chosen X y W) ⊆ pool H X t B := filter_subset _ _
  apply (lift h ht (by omega : t < X) hs hy hz hr ha).trans
  apply mul_le_mul_of_nonneg_right _ (read_nn ..)
  apply pow_le_pow_left₀ (by positivity)
  rw [good_card]
  exact hb hx hu ht hp hl hw hv hf hc

end MX76
