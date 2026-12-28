import Bin77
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

open MX75 (Band size_le log_up band_pos chosen budgetPhi ratioCost truncCost ok main_le phi_sum)
open MX54 (LS)
open MX73 (goodV)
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

theorem combined (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Band H l u R Z B →
    price H X t B l u R Z ≤ size H 22 := by
  filter_upwards [MX53.room53,paid w,paid_old ls sw] with H h ha hb
  intro X t l u R Z B hx hu ht g
  obtain ⟨hl,hz⟩ := log_up h g.small
  have hp := h.pos
  unfold price
  apply (add_le_add (ha ht g) (mul_le_mul_of_nonneg_left (hb hx hu ht g) hl)).trans
  calc
    _ ≤ size H 23 + (2*logScale H)*size H 24 :=
      add_le_add_right (mul_le_mul hz (size_le h (by decide)) (by unfold size;positivity)
        (by positivity)) _
    _ = 3*size H 23 := by unfold size;field_simp;ring
    _ ≤ logScale H * size H 23 := mul_le_mul_of_nonneg_right (by linarith [h.large])
      (by unfold size;positivity)
    _ = _ := by unfold size;field_simp

theorem direct (h : MX53.Room H) (g : Band H l u R Z B) (hl : 0 < l)
    (hs : Q ⊆ goodV X l u R Z) (t : ℕ) :
    ∑ q ∈ Q, table H X t B q ≤ price H X t B l u R Z := by
  apply le_trans _ (from_smaller H X t B (band_pos h g) l u Z)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => nt ..)
  intro q hq
  have he := MX73.unpeel hl (band_pos h g) (hs hq)
    (by decide : 0 < 1) (le_refl 1) (Nat.coprime_one_right X)
    (fun _ _ hp => hp.not_dvd_one)
  simpa using he

theorem signed (H X t q : ℕ) (B : ℝ) :
    |MX72.signed H X t q (centralTags H B)| ≤ 1/4 * table H X t B q := by
  rw [MX72.signed,table,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e _
  rw [MX72.unitSum,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ)<4),D]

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

theorem final75 (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z W k : ℕ} {P : Finset ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 0 < l → 1 ≤ W → W < R →
    Band H l (u*W^(2*k)) R Z B → (W:ℝ) ≤ MX48.cut H →
    (∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) → ∀ Q : Finset ℕ,
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q (goodV X l u R Z)) ≤
      MX73.main H B P (goodV X l u R Z) k + 32*MX53.B^2*size H 7 := by
  filter_upwards [MX53.room53,combined w ls sw] with H h hc
  intro X t l u R Z W k P B hx hu ht hl hw hr g hc' hp Q
  apply (table73 h hx hu ht hl hw hr g.len hc' hp B Q).trans
  exact add_le_add_right (MX75.recover h (hc hx hu ht g)) _

theorem alpha75 (w : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u R Z W k Y z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → 0 < l →
    1 < Y → 1 ≤ log Y → Y ≤ W → W < R →
    1 < z → 1 ≤ log z → log H ≤ z →
    Band H l (u*W^(2*k)) R Z B → (W:ℝ) ≤ MX48.cut H → ∀ Q : Finset ℕ,
    (∑ e ∈ centralTags H B, MX72.count H X t e (chosen X Y W) Q (goodV X l u R Z)) ≤
      MX72.C0 H B * (budgetPhi z * ((u:ℝ)/l) * MX75.eCost X Y W k) +
        32*MX53.B^2*size H 7 := by
  filter_upwards [MX53.room53,final75 w ls sw] with H h ha
  intro X t l u R Z W k Y z B hx hu ht hf hy hl hw hr hz hj hm g hcut Q
  have hp := h.big
  have hp' : 0 < X := by omega
  have hw' : 1 ≤ W := by omega
  have hh : 0 ≤ log W := log_nonneg (by exact_mod_cast hw')
  have hn : 0 ≤ MX75.eCost X Y W k := by
    have hd := log_nonneg (by simp : (1:ℝ) ≤ (W:ℝ)+1)
    have hi : 0 ≤ log Y := by linarith
    unfold MX75.eCost ratioCost truncCost;positivity
  have hu' : u ≤ H := (Nat.le_mul_of_pos_right _ (pow_pos hw' (2*k))).trans g.len
  apply (ha hx hu ht hf hw' hr g hcut (ok X Y W) Q).trans
  apply add_le_add_left
  apply (main_le hp' hy hl hw H B (goodV X l u R Z) k).trans
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (phi_sum hz hj hm hf hu' (filter_subset _ _)) hn)
  have := MX53.bp
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  unfold MX72.C0 MX65.bill;positivity


end MX77
