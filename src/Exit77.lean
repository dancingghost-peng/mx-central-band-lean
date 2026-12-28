import Paid77
import Separate77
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

theorem split77 (H X t q : ℕ) (B : ℝ) :
    MX72.signed H X t q (MX72.singleTags H B) = MX72.signed H X t q (centralTags H B) +
      MX72.signed H X t q (outside H B) :=
  (sum_filter_add_sum_filter_not (MX72.singleTags H B) (center H B) (MX72.unitSum H X t q)).symm

def left (B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then |MX72.signed H X t q (outside H B)| else MX65.charge H X t j q

def remainder77 (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, left B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/MX65.bill H B

theorem remove77 (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B C : ℝ)
    (hi : remainder77 B C) : MX76.remainder76 B (C+1) := by
  filter_upwards [hi,paid77 wei ls sw B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (mem_Icc.mp ht).2 hd
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [absolute,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX76.left,left,split77]
  split
  · exact abs_add_le .. 
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem back77 (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B C : ℝ)
    (hi : MX76.remainder76 B C) : remainder77 B (C+1) := by
  filter_upwards [hi,paid77 wei ls sw B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (mem_Icc.mp ht).2 hd
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [absolute,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX76.left,left,split77]
  split
  · exact (show |MX72.signed H X t q (outside H B)| ≤ _ by
      have he := abs_sub (MX72.signed H X t q (centralTags H B) + MX72.signed H X t q (outside H B))
        (MX72.signed H X t q (centralTags H B))
      rw [add_sub_cancel_left,add_comm (|_ + _|)] at he
      exact he) 
  · exact le_add_of_nonneg_left (abs_nonneg _)


theorem iff77 (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    (∃ C, 0 ≤ C ∧ MX76.remainder76 B C) ↔ (∃ C, 0 ≤ C ∧ remainder77 B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,back77 wei ls sw B C h⟩
  rintro ⟨C,hc,h⟩
  exact ⟨C+1,by positivity,remove77 wei ls sw B C h⟩

theorem exit77 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : remainder77 b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX76.exit76 L A R ls sw hb hd φ flat (by positivity : 0 ≤ C+1)
    (remove77 R.weil ls sw b C hi) X hx mask bad hm


end MX77
