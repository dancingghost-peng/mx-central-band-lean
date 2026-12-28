import Old77
import Harm77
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
open MX74 (floorSide)
open MX75 (oldConst old_pos logCost bins)
theorem subTags (H : ℕ) (B : ℝ) : centralTags H B ⊆ MX55.activeTags H :=
  fun _ h => (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1

theorem tags (a : MX53.Room H) (B : ℝ) :
    ((centralTags H B).card:ℝ) ≤ (logCost * logScale H)^4 := by
  have h : centralTags H B ⊆ MX55.activeTags H :=
    subTags H B
  have g : (centralTags H B).card ≤ (bins H).card^4 := by
    rw [bins,card_range]
    exact (card_le_card h).trans (MX55.tag_count H)
  apply (Nat.cast_le (α:=ℝ) |>.mpr g).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (MX75.number a) 4

theorem compact_old (ls : LS) (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hs : Q ⊆ Icc 1 Y) (hc : ∀ q ∈ Q, X.Coprime q)
    (hy : Y ≤ H) (hf : (Y:ℝ)*logScale H^128 ≤ floorSide H B) :
    (∑ q ∈ Q, table H X t B q) ≤ oldConst * size H 86 := by
  have hp := h.pos
  have hn : ((centralTags H B).card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (show centralTags H B ⊆ MX55.activeTags H from
      subTags H B))).trans (MX55.tag_bound h)
  unfold table
  rw [sum_comm]
  apply (sum_le_sum fun e he => each ls h hd sw hx hu ht hs hc hy hf he).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (mul_nonneg old_pos
    (by unfold size;positivity : 0 ≤ size H 94))).trans_eq (by unfold size;field_simp)

theorem smaller_moduli (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t Y : ℕ} {Q : Finset ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Q ⊆ Icc 1 Y → (∀ q ∈ Q, X.Coprime q) →
    Y ≤ H → (Y:ℝ)*logScale H^128 ≤ floorSide H B →
    (∑ q ∈ Q, table H X t B q) ≤ size H 85 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [MX53.room53,MX50.divs,MX54.exclude (MX69.old_intervals sw),
    h.eventually (eventually_ge_atTop oldConst)] with H a hd hs hh
  intro X t Y Q B hx hu ht hv hc hy hf
  change oldConst ≤ log H at hh
  have := a.pos
  apply (compact_old ls a hd hs hx hu ht hv hc hy hf).trans
  exact (mul_le_mul_of_nonneg_right (hh.trans a.lo)
    (by unfold size;positivity : 0 ≤ size H 86)).trans_eq (by unfold size;field_simp)


end MX77
