import Bill78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
open MX54 (LS)
open scoped Topology
def rectCharge (_B : ℝ) (H X t j q : ℕ) : ℝ :=
  if j=3 then |rect78 H X t q| else MX65.charge H X t j q

def rectBudget (B C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X B),
    (∑ q ∈ band (moduli H X B) d, rectCharge B H X t j q) ≤
      C*H/((logScale H)^2*saving H)/MX65.bill H B

theorem collect (B C : ℝ) (hi : rectBudget B C) :
    MX77.remainderWide B (C+1) := by
  filter_upwards [hi,billed B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (show band (moduli H X B) d ⊆ moduli H X B from filter_subset _ _)
    (mem_Icc.mp ht).2
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX77.leftWide,rectCharge]
  split
  · have hq := (abs_le.mp (abs_abs_sub_abs_le_abs_sub (MX72.signed H X t q (outside H)) (rect78 H X t q))).2
    change |MX72.signed H X t q (outside H)| ≤
      |MX72.signed H X t q (outside H) - rect78 H X t q| + |rect78 H X t q|
    linarith
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem uncollect (B C : ℝ) (hi : MX77.remainderWide B C) :
    rectBudget B (C+1) := by
  filter_upwards [hi,billed B] with H h ha
  intro X hx hu t ht j hj d hd
  have hp := ha hx hu (show band (moduli H X B) d ⊆ moduli H X B from filter_subset _ _)
    (mem_Icc.mp ht).2
  have he := h X hx hu t ht j hj d hd
  rw [add_mul,one_mul,add_div,add_div]
  rw [add_comm (C*(H:ℝ)/((logScale H)^2*saving H)/MX65.bill H B)]
  apply le_trans _ (add_le_add hp he)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [MX77.leftWide,rectCharge]
  split
  · have hq := (abs_le.mp (abs_abs_sub_abs_le_abs_sub (MX72.signed H X t q (outside H)) (rect78 H X t q))).1
    change |rect78 H X t q| ≤
      |MX72.signed H X t q (outside H) - rect78 H X t q| + |MX72.signed H X t q (outside H)|
    linarith
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem rect_iff (B : ℝ) :
    (∃ C, 0 ≤ C ∧ MX77.remainderWide B C) ↔ (∃ C, 0 ≤ C ∧ rectBudget B C) := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨C+1,by positivity,uncollect B C h⟩
  rintro ⟨C,hc,h⟩
  exact ⟨C+1,by positivity,collect B C h⟩

theorem exitRect (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (sw : MX69.SiegelWalfisz)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : rectBudget b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX77.exitWide L A R ls sw hb hd φ flat (by positivity : 0 ≤ C+1)
    (collect b C hi) X hx mask bad hm


end MX78
