import Delete72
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

open MX53 (Room)
open MX54 (PrimeSW)
open MX71 (cost part cpos)
open MX65 (bill bandInput charge)
variable {Q : Finset ℕ}

def signed (H X t q : ℕ) (E : Finset MX48.Ax) : ℝ := ∑ e ∈ E, unitSum H X t q e

theorem simple72 (a : Room H) (dv : MX50.Divs H) (sw : PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hq : Q ⊆ Icc 1 H) (hc : ∀ q ∈ Q, X.Coprime q) {E : Finset MX48.Ax} (he : E ⊆ activeTags H) :
    (∑ q ∈ Q, |‖part H X t q E‖ - (|signed H X t q E|)|) ≤ cost*size H 10 := by
  have hl := a.pos
  have hp := cpos
  have hb := MX53.bp
  apply le_trans (b:= ∑ q ∈ Q, ∑ e ∈ E, ‖skip H X t q e‖)
  · apply sum_le_sum
    intro q _
    rw [←Real.norm_eq_abs (signed H X t q E),←Complex.norm_real]
    apply (abs_norm_sub_norm_le ..).trans
    rw [MX71.part,signed,Complex.ofReal_sum,mul_sum,←sum_sub_distrib]
    exact norm_sum_le ..
  rw [sum_comm]
  apply le_trans (b:=∑ _e ∈ E, cost*size H 18)
  · apply sum_le_sum
    intro e _
    apply (strip a dv sw hx hu ht hq hc e).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold size;positivity)
    unfold cost;linarith [show 0 ≤ MX53.B^3 by positivity]
  rw [sum_const,nsmul_eq_mul]
  have hh : (E.card:ℝ) ≤ logScale H^8 := (Nat.cast_le.mpr (card_le_card he)).trans (MX55.tag_bound a)
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ cost * size H 18 by unfold size;positivity)).trans
  apply le_of_eq
  unfold size;field_simp

theorem paidClean (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) →
    (∑ q ∈ band (moduli H X B) d,
      |‖part H X t q (rem H B)‖ - (|signed H X t q (rem H B)|)|) ≤
        1*H/(logScale H ^ 2 * saving H)/bill H B := by
  filter_upwards [MX53.room53,MX50.divs,MX54.exclude (MX69.old_intervals sw),
    MX71.payment B] with H a dv g h
  intro X t d hx hu ht _
  apply le_trans _ h
  exact simple72 a dv g hx hu ht ((filter_subset ..).trans (MX55.small_moduli H X B))
    (fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2.2.1) (filter_subset ..)

theorem splitReal (H X t q : ℕ) (B : ℝ) :
    signed H X t q (rem H B) = signed H X t q (centralTags H B) +
      signed H X t q (singleTags H B) :=
  (sum_filter_add_sum_filter_not (rem H B) (pair H) (unitSum H X t q)).symm
def cleanCharge (B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then |signed H X t q (rem H B)| else charge H X t j q

def clean72 (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, cleanCharge B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/bill H B

theorem compareClean (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ j,
    |(∑ q ∈ band (moduli H X B) d, restCharge B H X t j q) -
      (∑ q ∈ band (moduli H X B) d, cleanCharge B H X t j q)| ≤
      1*H/((logScale H)^2*saving H)/bill H B := by
  filter_upwards [paidClean sw B] with H h
  intro X t d hx hu ht hb j
  have hp := h hx hu ht hb
  by_cases hj : j=3
  · subst j
    simp only [restCharge,cleanCharge,if_true,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans hp
  simp only [restCharge,cleanCharge,if_neg hj,sub_self,abs_zero]
  exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans hp

theorem reduceClean (sw : MX69.SiegelWalfisz) (B : ℝ) (C : ℝ) :
    (left72 B C → clean72 B (C+1)) ∧ (clean72 B C → left72 B (C+1)) := by
  have h := compareClean sw B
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

theorem equivClean (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ left72 B C) ↔ (∃ C, 0 ≤ C ∧ clean72 B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduceClean sw B C).1 h⟩
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduceClean sw B C).2 h⟩


theorem signedCriterion (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ bandInput B C) ↔ (∃ C, 0 ≤ C ∧ clean72 B C) :=
  (criterion72 base arith refs ls sw B).trans (equivClean sw B)
end MX72
