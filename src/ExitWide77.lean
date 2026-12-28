import Front77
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
open scoped Topology
theorem narrow (h : MX53.Room H) (hb : B ≤ breadth H) (X : ℕ) :
    moduli H X B ⊆ moduli H X (breadth H) := by
  intro q hq
  obtain ⟨hm,he,hc,hd⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hm,le_trans (show |_ - _| ≤ _ from he)
    (mul_le_mul_of_nonneg_right hb (log_nonneg h.oneL)),hc,hd⟩

theorem paidWide (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t (breadth H) (band (moduli H X B) d) ≤ MX76.quota H B := by
  filter_upwards [MX76.environs B,wide.eventually (eventually_ge_atTop B),widePower wei ls sw]
    with H e hb a
  intro X t d hx hu ht hd
  have hs := narrow e.room hb X
  have hi : d ∈ bands (moduli H X (breadth H)) := image_subset_image hs hd
  apply MX76.price_quota e
  refine ⟨e.room,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv]
  apply le_trans _ (a hx hu ht hi)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun q : ℕ => Nat.log 2 q = d) hs)
    (fun _ _ _ => abs_nonneg _)

theorem splitWide (H X t q : ℕ) (B : ℝ) :
    MX72.signed H X t q (MX72.singleTags H B) =
      MX72.signed H X t q (centralTags H (breadth H)) +
      MX72.signed H X t q (outside H (breadth H)) := by
  have hh : MX72.singleTags H B = MX72.singleTags H (breadth H) := by
    ext e
    exact single_iff .. 
  rw [hh,split77]

def leftWide (_B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then |MX72.signed H X t q (outside H (breadth H))| else MX65.charge H X t j q

def remainderWide (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, leftWide B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/MX65.bill H B

theorem removeWide (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B C : ℝ)
    (hi : remainderWide B C) : MX76.remainder76 B (C+1) := by
  filter_upwards [hi,paidWide wei ls sw B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (mem_Icc.mp ht).2 hd
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [absolute,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX76.left,leftWide,splitWide]
  split
  · exact abs_add_le .. 
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem backWide (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B C : ℝ)
    (hi : MX76.remainder76 B C) : remainderWide B (C+1) := by
  filter_upwards [hi,paidWide wei ls sw B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (mem_Icc.mp ht).2 hd
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [absolute,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX76.left,leftWide,splitWide]
  split
  · exact (show |MX72.signed H X t q (outside H (breadth H))| ≤ _ by
      have he := abs_sub (MX72.signed H X t q (centralTags H (breadth H)) + MX72.signed H X t q (outside H (breadth H)))
        (MX72.signed H X t q (centralTags H (breadth H)))
      rw [add_sub_cancel_left,add_comm (|_ + _|)] at he
      exact he) 
  · exact le_add_of_nonneg_left (abs_nonneg _)


theorem iffWide (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ MX76.remainder76 B C) ↔ (∃ C, 0 ≤ C ∧ remainderWide B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,backWide wei ls sw B C h⟩
  rintro ⟨C,hc,h⟩
  exact ⟨C+1,by positivity,removeWide wei ls sw B C h⟩

theorem exitWide (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : remainderWide b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX76.exit76 L A R ls sw hb hd φ flat (by positivity : 0 ≤ C+1)
    (removeWide R.weil ls sw b C hi) X hx mask bad hm


end MX77
