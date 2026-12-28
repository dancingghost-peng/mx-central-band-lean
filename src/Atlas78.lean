import Thin78
import Cells78
import Link78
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

def flats (H X t q : ℕ) (K : ℝ) :=
  (1:ℝ)/4 * ∑ e ∈ flying H t, flat H X t q (face H t e) K
def err (H X t q : ℕ) (K : ℝ) :=
  (1:ℝ)/4 * ∑ e ∈ flying H t, read X (debris H X t (face H t e) K) q
def remaining (H X t q : ℕ) (K : ℝ) :=
  MX72.signed H X t q (stayed H t) + flats H X t q K

theorem identity (H X t q : ℕ) (K : ℝ) :
    rest H X t q = remaining H X t q K + err H X t q K := by
  have hh (e : Ax) : value H X t q e (slice H X) =
      flat H X t q (face H t e) K + read X (debris H X t (face H t e) K) q := by
    change panel H X t q (face H t e) _ = _
    rw [partition_cells H X t q _ K,read,debris,sum_sigma]
    rfl
  rw [rest,scatter,remaining,flats,err]
  simp_rw [hh]
  rw [sum_add_distrib,mul_add,add_assoc]

theorem edges (B Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |err H X t q (rate H (Pwr+8))|) ≤ H / logScale H^Pwr := by
  filter_upwards [MX53.room53,edge_price (Pwr+8)] with H h hp
  intro X t Q hl hu hs ht
  have he : ((flying H t).card:ℝ) ≤ logScale H^8 :=
    (Nat.cast_le.mpr (card_le_card (fly_sub H t))).trans (MX55.tag_bound h)
  have hq : Q ⊆ Icc 1 X := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp (hs hq)).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply le_trans (b:=∑ q ∈ Q, ∑ e ∈ flying H t,
    |read X (debris H X t (face H t e) (rate H (Pwr+8))) q|)
  · apply sum_le_sum
    intro q _
    rw [err,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/4|≤1)).trans
      (abs_sum_le_sum_abs ..)
  rw [sum_comm]
  apply le_trans (b:=∑ _e ∈ flying H t, (H:ℝ)/logScale H^(Pwr+8))
  · apply sum_le_sum
    intro e hmem
    exact hp _ hl hu hq ht
  rw [sum_const,nsmul_eq_mul]
  have hn := h.pos
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [Real.rpow_add hn,show logScale H^(8:ℝ) = logScale H^(8:ℕ) by norm_cast]
  field_simp
  <;> exact le_rfl


end MX78
