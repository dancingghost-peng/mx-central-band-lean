import Tags85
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
open MX76 (quota)
open MX55 (sevenLarge)
open MX72 (signed rem singleTags)

theorem clean85 (B : ℝ) (w : Weil42) (ls : LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    (∑ q∈band (moduli H X B) d, |signed H X t q (rem H B)|) ≤ 5*quota H B := by
  filter_upwards [outside85 B w ls sw abl,MX77.paidWide w ls (sw69 sw) B,
    MX76.paid76 w ls (sw69 sw) B] with H h h₁ h₂
  intro X t d hx hu ht hd
  have a := h hx hu ht hd
  have b := h₁ hx hu ht hd
  have c := h₂ hx hu ht hd
  have he : 5*quota H B = quota H B + (quota H B + 3*quota H B) := by ring
  rw [he]
  apply le_trans _ (add_le_add c (add_le_add b a))
  unfold MX76.absolute MX77.absolute MX78.outside
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX72.splitReal,MX77.splitWide]
  exact (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))

/-- The entire four-factor row after inclusion of the older spectral regions.
No budget is requested for any other row. -/
theorem four_band (B : ℝ) (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    (∑ q∈band (moduli H X B) d, ‖MX55.upperSeven H X t q‖) ≤ 7*quota H B := by
  filter_upwards [clean85 B R.weil ls sw abl,MX72.compareClean (sw69 sw) B,
    MX72.compare72 L A R ls (sw69 sw) B] with H ha hb hc
  intro X t d hx hu ht hd
  have h₀ := ha hx hu ht hd
  have h₁ := (abs_le.mp (hb hx hu ht hd 3)).2
  have h₂ := (abs_le.mp (hc hx hu ht hd 3)).2
  simp only [MX72.cleanCharge,MX65.charge,if_true,one_mul] at h₁ h₂
  unfold quota at h₀ ⊢
  linarith only [h₀,h₁,h₂]

theorem four_all (B : ℝ) (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      sevenLarge H X t B ≤ 7*H/(logScale H^2*saving H) := by
  filter_upwards [four_band B L A R ls sw abl,MX53.room53] with H h a
  intro X t hx hu ht
  let Q := moduli H X B
  have hl := a.pos
  have hs : 0 < saving H := by unfold saving;positivity
  have hp : 0 < MX65.bill H B := by unfold MX65.bill;positivity
  unfold sevenLarge
  rw [←sum_fiberwise_of_maps_to (s:=Q) (t:=bands Q) (g:=Nat.log 2)
    (fun q hq => mem_image_of_mem _ hq)]
  apply (sum_le_sum (fun d hd => h hx hu ht hd)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (MX65.band_bill H X B) (by unfold quota;positivity :
    0 ≤ 7*quota H B)).trans
  unfold quota
  exact le_of_eq (by field_simp)

end MX85
