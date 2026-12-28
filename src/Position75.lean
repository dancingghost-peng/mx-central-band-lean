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

open MX72 (pass switched)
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

theorem tests (hw : 1 ≤ W) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) (k : ℕ) :
    MX73.mods {1} P k ⊆ Icc 1 (W^(2*k)) ∧ (∀ w ∈ MX73.mods {1} P k, X.Coprime w) := by
  constructor
  · intro w hm
    obtain ⟨v,hv,S,hs,hk,rfl⟩ := MX73.repr hm
    rw [MX72.pack,mem_singleton.mp hv,one_mul]
    exact mem_Icc.mpr (MX73.grow hs hk (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hw)
  intro w hm
  obtain ⟨v,hv,S,hs,hk,rfl⟩ := MX73.repr hm
  rw [MX72.pack,mem_singleton.mp hv,one_mul]
  by_contra hh
  obtain ⟨p,hpr,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact (hp p (hs ((MX73.detect (fun p h => (hp p h).1) hs hpr).mp hg))).2.2 hd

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
  apply (MX72.middle h ht hx hP hv (Icc 1 X) k B).trans
  apply add_le_add_right
  obtain ⟨ha,hb⟩ := tests hw hp k
  apply (MX73.recover h hx hu ht B hv (fun p h => (hp p h).1)
    (ha.trans (Icc_subset_Icc_right hy))).trans
  have hl : (∑ q ∈ MX73.mods {1} P k, MX73.table H X t B q) ≤ size H 84 :=
    (ho hx hu ht ha hb hy hf).trans (size_le h (by decide))
  simpa using (MX73.budget (j:=38) (A:=∑ q ∈ MX73.mods {1} P k, MX73.table H X t B q)
    h (C:=1) zero_le_one (by simpa using hl))

end MX75
