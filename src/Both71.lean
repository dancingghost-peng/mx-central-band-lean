import Reduce71
import OneTile71
import Classify71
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

namespace Both
def settled (H : ℕ) (e : MX48.Ax) := fits H e ∨ hasSingle H e
def Ttags (H : ℕ) := (activeTags H).filter (settled H)
def others (H : ℕ) := (activeTags H).filter fun e => ¬ settled H e

theorem residual_shape (he : e ∈ others H) (hx : x ∈ active55 H (H/2) e) :
    leftover (MX55.sorted55 x) := by
  obtain ⟨ha,hn⟩ := mem_filter.mp he
  have he' : e ∈ MX71.others H := mem_filter.mpr ⟨ha,fun h => hn (Or.inl h)⟩
  exact (classify71 he' hx).resolve_right fun h => hn (Or.inr h)

theorem residual_exists (he : e ∈ others H) :
    ∃ x ∈ active55 H (H/2) e, leftover (MX55.sorted55 x) := by
  obtain ⟨x,hx,hl,ht,_⟩ := MX55.witness55 (mem_filter.mp he).1
  have h : x ∈ active55 H (H/2) e := mem_filter.mpr ⟨hx,hl,ht⟩
  exact ⟨x,h,residual_shape he h⟩

theorem partition (H X t q : ℕ) :
    MX55.upperSeven H X t q =
      part H X t q (Ttags H) + part H X t q (others H) := by
  rw [MX55.upperSeven,part,part,←mul_add,Ttags,others,sum_filter_add_sum_filter_not]
theorem transfer71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ e ∈ Ttags H,
    (∑ q ∈ band (moduli H X B) d, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤
      cost * size H 18 := by
  filter_upwards [MX71.transfer71 base arith refs ls sw B,K1.tile71 base arith refs ls sw B,MX53.room53,
    MX54.exclude (MX69.old_intervals sw)] with H h0 h a hp
  intro X t d hx hu ht hb e he
  rcases (mem_filter.mp he).2 with hF|⟨σ,⟨w⟩⟩
  · exact h0 hx hu ht hb e (mem_filter.mpr ⟨(mem_filter.mp he).1,hF⟩)
  let S := band (moduli H X B) d
  have q0 : S ⊆ Icc 1 H := (filter_subset ..).trans (MX55.small_moduli H X B)
  have h1 := h hx hu ht hb w
  have h2 := low_cost a q0
  apply le_trans (b:=∑ q ∈ S, (|scaled H X t q (oriented e σ)| + size H 196 / q.totient))
  · apply sum_le_sum
    intro q hq
    have hh := mem_Icc.mp (q0 hq)
    have hc : X.Coprime q := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
    rw [scaled,←rotate]
    exact one_high a hp ht hh.1 hh.2 hc
  rw [sum_add_distrib]
  exact (add_le_add h1 h2).trans (le_of_eq (by unfold cost;ring))
theorem total71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → ∀ E ⊆ Ttags H,
    (∑ q ∈ band (moduli H X B) d, ‖part H X t q E‖) ≤
      cost * size H 10 := by
  filter_upwards [transfer71 base arith refs ls sw B,MX53.room53] with H h a
  intro X t d hx hu ht hb E he
  have hl := a.pos
  have hp := cpos
  let S := band (moduli H X B) d
  apply le_trans (b:=∑ q ∈ S, ∑ e ∈ E, ‖-(1:ℂ)/4 * highTile H t X q e‖)
  · apply sum_le_sum
    intro q _
    rw [part,mul_sum]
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

theorem difference (H X t q : ℕ) :
    |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖| ≤
      ‖part H X t q (Ttags H)‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [partition,add_sub_cancel_right]

theorem remainder71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖|) ≤ cost * size H 10 := by
  filter_upwards [total71 base arith refs ls sw B] with H h
  intro X t d hx hu ht hb
  exact (sum_le_sum fun q _ => difference H X t q).trans
    (h hx hu ht hb _ (Finset.Subset.refl _))

theorem global71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    (∑ q ∈ moduli H X B,
      |‖MX55.upperSeven H X t q‖ - ‖part H X t q (others H)‖|) ≤ cost * size H 8 := by
  filter_upwards [remainder71 base arith refs ls sw B,MX53.room53] with H h a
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
theorem paid71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X B) → 
    (∑ q ∈ band (moduli H X B) d,
      |MX65.charge H X t 3 q - ‖part H X t q (others H)‖|) ≤
        1 * H / (logScale H ^ 2 * saving H) / bill H B := by
  filter_upwards [remainder71 base arith refs ls sw B,payment B] with H h hp
  intro X t d hx hu ht hb
  simp only [MX65.charge,if_true]
  exact (h hx hu ht hb).trans hp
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

end Both
end MX71
