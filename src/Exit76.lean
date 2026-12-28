import Paid76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

open MX48 (band bands moduli)
open MX72 (signed singleTags)
open MX54 (LS)
open scoped Topology

def left (B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then |signed H X t q (singleTags H B)| else MX65.charge H X t j q

def remainder76 (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, left B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/MX65.bill H B

theorem remove76 (wei : Weil42) (ls : LS) (sw : MX69.SiegelWalfisz) (B C : ℝ)
    (hi : remainder76 B C) : MX72.clean72 B (C+1) := by
  filter_upwards [hi,paid76 wei ls sw B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (mem_Icc.mp ht).2 hd
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [absolute,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX72.cleanCharge,left,MX72.splitReal]
  split
  · exact abs_add_le .. 
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem exit76 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : remainder76 b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX72.exit72 L A R ls sw hb hd φ flat (by positivity : 0 ≤ C+1)
    (remove76 R.weil ls sw b C hi) X hx mask bad hm

end MX76
