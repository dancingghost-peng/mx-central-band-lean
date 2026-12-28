import Row85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
open MX83 (Positive83 sw69)
open MX54 (LS)
open MX55 (fixed highCharge highPrice sevenLarge finalCost)
open scoped Topology

/-- This is an explicit finite number, not an assumed distribution estimate. -/
def six (H X : ℕ) (b : ℝ) (t : ℕ) :=
  ∑ j ∈ (range 7).erase 3, MX48.cost (fixed H) X t (moduli H X b) (4+j)

def peak (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image (six H X b))).max' (insert_nonempty ..)

theorem split_six (H X t : ℕ) (b : ℝ) :
    highCharge H X b t = sevenLarge H X t b + six H X b t := by
  unfold highCharge six
  rw [←add_sum_erase _ _ (show 3 ∈ range 7 by decide),if_pos rfl]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1)

theorem raw_seven (B : ℝ) (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      MX48.cost (fixed H) X t (moduli H X B) 7 ≤
        7*H/(logScale H^2*saving H) + MX55.size H 186 := by
  filter_upwards [four_all B L A R ls sw abl,
    MX55.actual_seven (MX69.old_intervals (sw69 sw))] with H ha hb
  intro X t hx hu ht
  linarith only [ha hx hu ht,(abs_le.mp (hb X t ht B)).2]

theorem table85 (B : ℝ) (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X : ℕ}, H ≤ X → X < 2*H →
      highPrice H X B ≤ 7*H/(logScale H^2*saving H) + peak H X B := by
  filter_upwards [four_all B L A R ls sw abl,MX53.room53] with H h a
  intro X hx hu
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hh
  · have hl := a.pos
    have hs : 0 < saving H := by unfold saving;positivity
    have hp : 0 ≤ peak H X B := le_max' _ 0 (mem_insert_self ..)
    positivity
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
  rw [split_six]
  exact add_le_add (h hx hu (mem_Icc.mp ht).2)
    (le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ ht)))

def remainder (base : ℝ) (H : ℕ) := (252/base)/saving H + finalCost base H

theorem remainder_zero (base : ℝ) : Tendsto (remainder base) atTop (𝓝 0) := by
  have ht := (saving_infty.const_div_atTop (252/base)).add (MX55.final_zero base)
  rw [zero_add] at ht
  exact ht

def scaled (base b : ℝ) (H X : ℕ) :=
  36 * peak H X b * (logScale H)^2 / (base*H)

/-- Uniform estimate for the original, without assuming estimates on the six remaining rows. -/
theorem exit85 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
    ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
    |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
      scaled base b H X + remainder base H := by
  filter_upwards [MX55.original_high (b:=b) L A R ls (MX69.old_intervals (sw69 sw)) hb hd φ flat,
    table85 b L A R ls sw abl,MX53.room53] with H h hp a
  intro X hx hu mask bad inst hm
  apply (h X hx hu mask bad hm).trans
  have hH : 0 < H := by have := a.big;omega
  have hl := a.pos
  have hs : 0 < saving H := by unfold saving;positivity
  unfold scaled remainder
  rw [←add_assoc]
  apply add_le_add_left
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hp hx hu) (by norm_num : (0:ℝ) ≤ 36)) (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  exact le_of_eq (by field_simp;ring)

/-- The normalized excess over the explicit six-row term tends to zero. -/
theorem excess85 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => max 0 (|original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ| - scaled base b H (X H))) atTop (𝓝 0) := by
  have h : Tendsto (fun H => max 0 (remainder base H)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(0:ℝ))).max (remainder_zero base)
  refine squeeze_zero' (Eventually.of_forall fun _ => le_max_left ..) ?_ h
  filter_upwards [exit85 (b:=b) L A R ls sw abl hb hd φ flat,hx] with H a u
  apply max_le_max le_rfl
  exact sub_le_iff_le_add'.mpr (a _ u.1 u.2 _ (bad H) (hm H))

end MX85
