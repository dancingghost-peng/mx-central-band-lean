import Compact77
import Main77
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

open MX54 (LS)
open MX72 (switched pass)
open MX74 (floorSide)
open MX75 (tests size_le main_le eCost chosen ok)
def positions (H X t : ℕ) (B : ℝ) (P : Finset ℕ) :=
  ∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e,
    if pass P (X-x.prod) then (1:ℝ) else 0

theorem incl (h : MX53.Room H) (hx : H ≤ X) (ht : t ≤ H/2) (P : Finset ℕ) (B : ℝ) :
    positions H X t B P ≤
    ∑ e ∈ centralTags H B, MX72.count H X t e P (Icc 1 X) {1} := by
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro x he
  have hp := h.big
  have hf := (MX74.support he).2
  have hn : 0 < X - x.prod := by omega
  split
  · rename_i hg
    have hh : X-x.prod ∈ switched P (Icc 1 X) {1} (X-x.prod) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,Nat.sub_le ..⟩,dvd_refl _,
        mem_singleton.mpr (Nat.div_self hn),hg⟩
    exact_mod_cast (show 1 ≤ (switched P (Icc 1 X) {1} (X-x.prod)).card from
      card_pos.mpr ⟨_,hh⟩)
  exact Nat.cast_nonneg _

theorem position75 (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t W k : ℕ} {P : Finset ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 1 ≤ W → W^(2*k) ≤ H →
    (↑(W^(2*k):ℕ):ℝ)*logScale H^128 ≤ floorSide H B → (W:ℝ) ≤ MX48.cut H →
    (∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) →
    positions H X t B P ≤ MX73.main H B P {1} k + 32*MX53.B^2*size H 38 := by
  filter_upwards [MX53.room53,smaller_moduli ls sw] with H h ho
  intro X t W k P B hx hu ht hw hy hf hcut hp
  have hv : ∀ v ∈ ({1} : Finset ℕ), 0 < v := by simp
  have hP : MX72.okP H X P := fun p h => ⟨(hp p h).1,
    (Nat.cast_le.mpr (hp p h).2.1).trans hcut,(hp p h).2.2⟩
  apply (incl h hx ht P B).trans
  apply (middle h ht hx hP hv (Icc 1 X) k B).trans
  apply add_le_add_right
  obtain ⟨ha,hb⟩ := tests hw hp k
  apply (recover h hx hu ht B hv (fun p h => (hp p h).1)
    (ha.trans (Icc_subset_Icc_right hy))).trans
  have hl : (∑ q ∈ MX73.mods {1} P k, table H X t B q) ≤ size H 84 :=
    (ho hx hu ht ha hb hy hf).trans (size_le h (by decide))
  simpa using (MX73.budget (j:=38) (A:=∑ q ∈ MX73.mods {1} P k, table H X t B q)
    h (C:=1) zero_le_one (by simpa using hl))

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


end MX77
