import Tile75
import Pay75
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

theorem compact_old (ls : LS) (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hs : Q ⊆ Icc 1 Y) (hc : ∀ q ∈ Q, X.Coprime q)
    (hy : Y ≤ H) (hf : (Y:ℝ)*logScale H^128 ≤ floorSide H B) :
    (∑ q ∈ Q, MX73.table H X t B q) ≤ oldConst * size H 86 := by
  have hp := h.pos
  have hn : ((centralTags H B).card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (show centralTags H B ⊆ MX55.activeTags H from
      (filter_subset _ _).trans (filter_subset _ _)))).trans (MX55.tag_bound h)
  unfold MX73.table
  rw [sum_comm]
  apply (sum_le_sum fun e he => each ls h hd sw hx hu ht hs hc hy hf he).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (mul_nonneg old_pos
    (by unfold size;positivity : 0 ≤ size H 94))).trans_eq (by unfold size;field_simp)

theorem smaller_moduli (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t Y : ℕ} {Q : Finset ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Q ⊆ Icc 1 Y → (∀ q ∈ Q, X.Coprime q) →
    Y ≤ H → (Y:ℝ)*logScale H^128 ≤ floorSide H B →
    (∑ q ∈ Q, MX73.table H X t B q) ≤ size H 85 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [MX53.room53,MX50.divs,MX54.exclude (MX69.old_intervals sw),
    h.eventually (eventually_ge_atTop oldConst)] with H a hd hs hh
  intro X t Y Q B hx hu ht hv hc hy hf
  change oldConst ≤ log H at hh
  have := a.pos
  apply (compact_old ls a hd hs hx hu ht hv hc hy hf).trans
  exact (mul_le_mul_of_nonneg_right (hh.trans a.lo)
    (by unfold size;positivity : 0 ≤ size H 86)).trans_eq (by unfold size;field_simp)

theorem paid_old (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Band H l u R Z B →
    old H X t B l u R Z ≤ size H 85 := by
  filter_upwards [smaller_moduli ls sw] with H ho
  intro X t l u R Z B hx hu ht g
  apply ho hx hu ht _ (fun q h => (mem_filter.mp h).2.2)
    ((Nat.div_le_self u R).trans g.len) g.high
  intro d hd
  exact mem_Icc.mpr ⟨(mem_filter.mp hd).2.1,(mem_Icc.mp (mem_filter.mp hd).1).2⟩

theorem log_up (h : MX53.Room H) (hu : Z ≤ H) :
    0 ≤ 1+log Z ∧ 1+log Z ≤ 2*logScale H := by
  by_cases hz : 0 < Z
  · have hl := log_le_log (by exact_mod_cast hz : (0:ℝ) < Z) (Nat.cast_le.mpr hu)
    have ha := log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ Z)
    constructor <;> linarith [h.lo,h.oneL]
  rw [show Z = 0 by omega,Nat.cast_zero,log_zero]
  constructor <;> linarith [h.oneL]

theorem combined (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Band H l u R Z B →
    price H X t B l u R Z ≤ size H 22 := by
  filter_upwards [MX53.room53,paid w,paid_old ls sw] with H h ha hb
  intro X t l u R Z B hx hu ht g
  obtain ⟨hl,hz⟩ := log_up h g.small
  have hp := h.pos
  unfold MX73.price
  apply (add_le_add (ha ht g) (mul_le_mul_of_nonneg_left (hb hx hu ht g) hl)).trans
  calc
    _ ≤ size H 23 + (2*logScale H)*size H 24 :=
      add_le_add_right (mul_le_mul hz (size_le h (by decide)) (by unfold size;positivity)
        (by positivity)) _
    _ = 3*size H 23 := by unfold size;field_simp;ring
    _ ≤ logScale H * size H 23 := mul_le_mul_of_nonneg_right (by linarith [h.large])
      (by unfold size;positivity)
    _ = _ := by unfold size;field_simp

end MX75
