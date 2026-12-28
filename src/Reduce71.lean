import Payment71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

open MX65 (bill bandInput charge)

/-- Row 7 without the whole tags settled by the two-factor K estimate. -/
def restCharge (H X t j q : ℕ) : ℝ :=
  if j=3 then ‖part H X t q (others H)‖ else charge H X t j q

def left71 (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, restCharge H X t j q) ≤
      C*H/((logScale H)^2*saving H)/bill H B

theorem compare71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ j,
    |(∑ q ∈ band (moduli H X B) d, charge H X t j q) -
      (∑ q ∈ band (moduli H X B) d, restCharge H X t j q)| ≤
      1*H/((logScale H)^2*saving H)/bill H B := by
  filter_upwards [paid71 base arith refs ls sw B] with H h
  intro X t d hx hu ht hb j
  have hp := h hx hu ht hb
  by_cases hj : j=3
  · subst j
    simp only [restCharge,if_true,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans hp
  simp only [restCharge,if_neg hj,sub_self,abs_zero]
  exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans hp

theorem reduce71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) (C : ℝ) :
    (bandInput B C → left71 B (C+1)) ∧ (left71 B C → bandInput B (C+1)) := by
  have h := compare71 base arith refs ls sw B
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

theorem criterion71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ bandInput B C) ↔ (∃ C, 0 ≤ C ∧ left71 B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduce71 base arith refs ls sw B C).1 h⟩
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,(reduce71 base arith refs ls sw B C).2 h⟩
end MX71
