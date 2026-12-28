import Bins75
import Gap75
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

def unitCost (H : ℕ) : ℝ :=
  (logCost*logScale H)^4 * (2*MX53.B^2*(12805120*(2*H)*logScale H^2*(3/logScale H^32)))
def totalCost : ℝ := 24*12805120*MX53.B^2*logCost^5

theorem ucn (a : MX53.Room H) : 0 ≤ unitCost H := by
  have := a.pos
  have := lc
  unfold unitCost;positivity

theorem invoice (a : MX53.Room H) :
    (bins H).card * unitCost H * (2*logScale H) ≤ totalCost * MX55.size H 24 := by
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (number a) (ucn a)) (by positivity)).trans
  exact le_of_eq (by unfold unitCost totalCost MX55.size;field_simp;ring)

theorem price_bin (a : MX53.Room H)
    (hd : (d:ℝ)*logScale H ^ 128 ≤ floorSide H B) (hr : logScale H ^ 64 ≤ (r:ℝ)) :
    ((centralTags H B).card:ℝ)*chargeTag H d r B ≤ unitCost H * (1/(d:ℝ)) := by
  have ht := tags a B
  have hs := narrow a hd hr
  have hl := a.pos
  have hg : 0 ≤ gap H d r B := by unfold gap;positivity
  apply (mul_le_mul ht (le_refl (chargeTag H d r B))
      (by unfold chargeTag;positivity) (by positivity)).trans
  unfold chargeTag
  apply le_trans (b:=(logCost*logScale H)^4*
    (2*MX53.B^2*(12805120 * (2*H/(d:ℝ)) * logScale H ^ 2 * (3/logScale H^32))))
  · gcongr
  exact le_of_eq (by unfold unitCost;ring)

theorem aggregate (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ},
      t ≤ H/2 → Band H l u R Z B →
      changes H X t B l u R Z ≤ totalCost * MX55.size H 24 := by
  filter_upwards [MX53.room53,MX74.batch74 w] with H a hb
  intro X t l u R Z B ht g
  apply le_trans _ (invoice a)
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic a g.len X l R Z)
    (mul_nonneg (Nat.cast_nonneg _) (ucn a)))
  rw [mul_sum,changes]
  apply sum_le_sum
  intro d hd
  obtain ⟨hl,hh,hm⟩ := within g hd
  rw [split g.small,mul_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j _
  by_cases hn : (fiber X d R Z j).Nonempty
  · obtain ⟨h1,h2⟩ := location hn
    have h3 : logScale H^64 ≤ (↑(2^j:ℕ):ℝ) := by
      have h : (R:ℝ) ≤ 2*(↑(2^j:ℕ):ℝ) := by exact_mod_cast h1
      linarith only [h,g.start]
    exact (hb ht hl hh (smaller a hm).1 (by positivity : 0 < (2:ℕ)^j)
      ((Nat.cast_le.mpr h2).trans g.cutoff) (sieved X d R Z j) (mem_filter.mp hd).2.2).trans
        (price_bin a hm h3)
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  exact mul_nonneg (ucn a) (by positivity)

theorem paid (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ},
      t ≤ H/2 → Band H l u R Z B →
      changes H X t B l u R Z ≤ MX55.size H 23 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [MX53.room53,aggregate w,h.eventually (eventually_ge_atTop totalCost)] with H a hb hh
  intro X t l u R Z B ht g
  change totalCost ≤ log H at hh
  have := a.pos
  apply (hb ht g).trans
  exact (mul_le_mul_of_nonneg_right (hh.trans a.lo)
    (by unfold MX55.size;positivity : 0 ≤ MX55.size H 24)).trans_eq
      (by unfold MX55.size;field_simp)

end MX75
