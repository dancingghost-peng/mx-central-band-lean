import Index77
import Compact77
import Raise77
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

open MX74 (Sieve chargeTag stepD floorSide gap)
open MX75 (bins Band logCost unitCost totalCost narrow invoice harmonic ucn split within
  sieved smaller location fiber)
theorem batch74 (W : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d r : ℕ} {P : Finset ℕ} {B : ℝ},
    t ≤ H/2 → (H:ℝ)^(46/100:ℝ) ≤ d → d ≤ H → (d:ℝ) ≤ floorSide H B →
    0 < r → (r:ℝ) ≤ (H:ℝ)^(19/1000:ℝ) → Sieve X d r P → X.Coprime d →
    (∑ p ∈ P, liftD H X t B d p) ≤
      (centralTags H B).card * chargeTag H d r B := by
  filter_upwards [MX53.room53,MX50.divs,eventually_ge_atTop 4] with H a hs hb
  intro X t d r P B ht hl hd hm hr hu hp hc
  change (∑ p ∈ P, ∑ e ∈ centralTags H B, |stepD H X t d p e|) ≤ _
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ he => local_raise W a hs hb ht hl hd hm hr hu hp hc he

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
  filter_upwards [MX53.room53,batch74 w] with H a hb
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


end MX77
