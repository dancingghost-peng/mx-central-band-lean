import Transfer72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}
open MX48 (lab moduli_gt)
open MX53 (Room room53)
open MX71 (cost scaled part)
open MX54 (LS PrimeSW)
open MX56 (outside_turn tile_turn tile_prefix)
variable {Q : Finset ℕ}

open MX71 (cpos)

def settled (H : ℕ) (B : ℝ) (e : MX48.Ax) := covered H e ∨ wins H B e
def allTags (H : ℕ) (B : ℝ) := (activeTags H).filter (settled H B)
def rem (H : ℕ) (B : ℝ) := (activeTags H).filter fun e => ¬settled H B e

theorem partition (H X t q : ℕ) (B : ℝ) :
    MX55.upperSeven H X t q = part H X t q (allTags H B) + part H X t q (rem H B) := by
  rw [MX55.upperSeven,MX71.part,MX71.part,←mul_add,allTags,rem,sum_filter_add_sum_filter_not]

theorem transfer72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ e ∈ allTags H B,
    (∑ q ∈ band (moduli H X B) d, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤ cost * size H 18 := by
  filter_upwards [MX71.Both.transfer71 base arith refs ls sw B,
    W72 refs.weil ls sw B,B72 refs.weil ls sw B] with H hT hW hB
  intro X t d hx hu ht hb e he
  obtain ⟨ha,h⟩ := mem_filter.mp he
  rcases h with (h|h)|h
  · exact hT hx hu ht hb e (mem_filter.mpr ⟨ha,h⟩)
  · exact hW hx hu ht hb e (mem_filter.mpr ⟨ha,h⟩)
  · exact hB hx hu ht hb e ha h

theorem total72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ E ⊆ allTags H B,
    (∑ q ∈ band (moduli H X B) d, ‖part H X t q E‖) ≤
      cost * size H 10 := by
  filter_upwards [transfer72 base arith refs ls sw B,MX53.room53] with H h a
  intro X t d hx hu ht hb E he
  have hl := a.pos
  have hp := cpos
  let S := band (moduli H X B) d
  apply le_trans (b:=∑ q ∈ S, ∑ e ∈ E, ‖-(1:ℂ)/4 * highTile H t X q e‖)
  · apply sum_le_sum
    intro q _
    rw [MX71.part,mul_sum]
    exact norm_sum_le ..
  rw [sum_comm]
  apply le_trans (b:= ∑ _e ∈ E, cost * size H 18)
  · exact sum_le_sum fun e ha => h hx hu ht hb e (he ha)
  rw [sum_const,nsmul_eq_mul]
  have hc : (E.card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (he.trans (filter_subset ..)))).trans (MX55.tag_bound a)
  apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ cost * size H 18 by unfold size;positivity)).trans
  apply le_of_eq
  unfold size;field_simp

theorem difference (B : ℝ) (H X t q : ℕ) :
    |‖MX55.upperSeven H X t q‖ - ‖part H X t q (rem H B)‖| ≤
      ‖part H X t q (allTags H B)‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [partition,add_sub_cancel_right]

theorem remainder72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (rem H B)‖|) ≤ cost * size H 10 := by
  filter_upwards [total72 base arith refs ls sw B] with H h
  intro X t d hx hu ht hb
  exact (sum_le_sum fun q _ => difference B H X t q).trans
    (h hx hu ht hb _ (Finset.Subset.refl _))

theorem global72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    (∑ q ∈ moduli H X B,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (rem H B)‖|) ≤ cost * size H 8 := by
  filter_upwards [remainder72 base arith refs ls sw B,MX53.room53] with H h a
  intro X t hx hu ht
  have hl := a.pos
  have hp := cpos
  let Q := moduli H X B
  rw [← sum_fiberwise_of_maps_to (s:=Q) (t:=bands Q) (g:=Nat.log 2)
    (fun q hq => mem_image_of_mem _ hq)]
  apply le_trans (b:=∑ _d ∈ bands Q, cost * size H 10)
  · exact sum_le_sum fun d hd => h hx hu ht hd
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((MX53.counts a).2 X B)
    (show 0 ≤ cost * size H 10 by unfold size;positivity)).trans
  apply le_of_eq
  unfold size;field_simp

open MX65 (bill bandInput charge)
theorem paid72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |MX65.charge H X t 3 q - ‖part H X t q (rem H B)‖|) ≤
        1 * H / (logScale H ^ 2 * saving H) / bill H B := by
  filter_upwards [remainder72 base arith refs ls sw B,MX71.payment B] with H h hp
  intro X t d hx hu ht hb
  simp only [MX65.charge,if_true]
  exact (h hx hu ht hb).trans hp
def restCharge (B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then ‖part H X t q (rem H B)‖ else charge H X t j q

def left72 (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, restCharge B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/bill H B

theorem compare72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ j,
    |(∑ q ∈ band (moduli H X B) d, charge H X t j q) -
      (∑ q ∈ band (moduli H X B) d, restCharge B H X t j q)| ≤
      1*H/((logScale H)^2*saving H)/bill H B := by
  filter_upwards [paid72 base arith refs ls sw B] with H h
  intro X t d hx hu ht hb j
  have hp := h hx hu ht hb
  by_cases hj : j=3
  · subst j
    simp only [restCharge,if_true,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans hp
  simp only [restCharge,if_neg hj,sub_self,abs_zero]
  exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans hp

theorem reduce72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) (C : ℝ) :
    (bandInput B C → left72 B (C+1)) ∧ (left72 B C → bandInput B (C+1)) := by
  have h := compare72 base arith refs ls sw B
  constructor
  · intro hi
    filter_upwards [h,hi] with H he hh
    intro X hx hu t ht j hj d hd
    have h₀ := (abs_le.mp (he hx hu (mem_Icc.mp ht).2 hd j)).1
    have h₁ := hh X hx hu t ht j hj d hd
    rw [add_mul,add_div,add_div]
    linarith only [h₀,h₁]
  · intro hi
    filter_upwards [h,hi] with H he hh
    intro X hx hu t ht j hj d hd
    have h₀ := (abs_le.mp (he hx hu (mem_Icc.mp ht).2 hd j)).2
    have h₁ := hh X hx hu t ht j hj d hd
    rw [add_mul,add_div,add_div]
    linarith only [h₀,h₁]

theorem criterion72 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ bandInput B C) ↔ (∃ C, 0 ≤ C ∧ left72 B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduce72 base arith refs ls sw B C).1 h⟩
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduce72 base arith refs ls sw B C).2 h⟩


end MX72
