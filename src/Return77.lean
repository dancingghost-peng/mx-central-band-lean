import Pool77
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

open MX76 (clean reads bill holder readCost nreads priceB read_nn Scales root_le clearQ price16 reads_nn)
open MX75 (chosen)
variable {S : Finset Four}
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

theorem beta76 (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t W k y Y Z r : ℕ} {B : ℝ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → 1 < y → 1 ≤ log y → y ≤ W → W^(2*k) ≤ H →
    (↑(W^(2*k):ℕ):ℝ)*logScale H^128 ≤ MX74.floorSide H B → (W:ℝ) ≤ MX48.cut H →
    1 < Y → 0 < Z → X ≤ (Z+1)^r → (∀ q ∈ Q, clean Y Z q) →
    bill (good H X t B (MX75.chosen X y W)) X Q ^16 ≤
      priceB H X y W k B ^15 * readCost X Y r := by
  filter_upwards [MX53.room53,beta75 ls sw] with H h hb
  intro X t W k y Y Z r B Q hx hu ht hp hl hw hv hf hc hy hz hr ha
  have hh := h.big
  have hs : good H X t B (MX75.chosen X y W) ⊆ pool H X t B := filter_subset _ _
  apply (lift h ht (by omega : t < X) hs hy hz hr ha).trans
  apply mul_le_mul_of_nonneg_right _ (read_nn ..)
  apply pow_le_pow_left₀ (by positivity)
  rw [good_card]
  exact hb hx hu ht hp hl hw hv hf hc

theorem restored (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u Y w y W k Z r z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Scales H l u Y w y W k Z r z B → ∀ Q : Finset ℕ,
    bill (good H X t B (chosen X y W)) X (clearQ Y Z Q) ≤ price16 H X Y y W k r B := by
  filter_upwards [beta76 ls sw] with H h
  intro X t l u Y w y W k Z r z B hx hu ht s Q
  have hy := s.Yw.trans s.wy
  have hyp := s.Yp.trans_le hy
  have hz := hyp.trans_le (s.yW.trans s.WZ)
  have hlog := s.Ylog.trans
    (log_le_log (by exact_mod_cast (show 0 < Y by have := s.Yp;omega)) (Nat.cast_le.mpr hy))
  apply root_le (reads_nn ..)
  exact h hx hu ht hyp hlog s.yW s.len s.beta s.cut s.Yp (by omega : 0 < Z)
    (hu.le.trans s.cap) (fun _ h => (mem_filter.mp h).2)


end MX77
