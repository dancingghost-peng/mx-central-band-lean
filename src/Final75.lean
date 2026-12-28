import Direct75
import Minor75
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
theorem original75 (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → 0 < l → Band H l u R Z B →
    Q ⊆ goodV X l u R Z →
    ∑ q ∈ Q, |MX72.signed H X t q (centralTags H B)| ≤ 1/4 * size H 22 := by
  filter_upwards [MX53.room53,combined w ls sw] with H h hc
  intro X t l u R Z B Q hx hu ht hl g hs
  apply (sum_le_sum fun q _ => signed H X t q B).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((direct h g hl hs t).trans (hc hx hu ht g)) (by norm_num)

theorem recover (h : MX53.Room H) {A : ℝ} (ha : A ≤ size H 22) :
    √(A * MX73.cost H) ≤ 32 * MX53.B^2 * size H 7 := by
  simpa using (MX73.budget (j:=7) (A:=A) h (C:=1) zero_le_one (by simpa using ha))

theorem final75 (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z W k : ℕ} {P : Finset ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 0 < l → 1 ≤ W → W < R →
    Band H l (u*W^(2*k)) R Z B → (W:ℝ) ≤ MX48.cut H →
    (∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) → ∀ Q : Finset ℕ,
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q (goodV X l u R Z)) ≤
      MX73.main H B P (goodV X l u R Z) k + 32*MX53.B^2*size H 7 := by
  filter_upwards [MX53.room53,combined w ls sw] with H h hc
  intro X t l u R Z W k P B hx hu ht hl hw hr g hc' hp Q
  apply (MX73.table73 h hx hu ht hl hw hr g.len hc' hp B Q).trans
  exact add_le_add_right (recover h (hc hx hu ht g)) _

end MX75
