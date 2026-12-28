import Budget78
import Restore78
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

def rest (H X t q : ℕ) :=
  MX72.signed H X t q (stayed H t) + scatter H X t q (slice H X)

theorem oriented_eq (H X t q : ℕ) (e : Ax) :
    MX72.unitSum H X t q e = -(1:ℝ)/4 * value H X t q e (trueV H X) := by
  rw [rotate H X t q e (turn H t e),MX72.unitSum,original_grid]
  rfl

theorem partition (H X t q : ℕ) :
    MX72.signed H X t q (outside H) =
    MX72.signed H X t q (flying H t) + MX72.signed H X t q (stayed H t) :=
  (sum_filter_add_sum_filter_not (outside H) (big H t) (MX72.unitSum H X t q)).symm

theorem link (hc : (y0 H:ℝ) ≤ cut H) (X t q : ℕ) :
    MX72.signed H X t q (outside H) = rest H X t q - scatter H X t q (unit (y0 H) X) := by
  have hh (e : Ax) : value H X t q e (unit (y0 H) X) =
      value H X t q e (trueV H X) + value H X t q e (slice H X) :=
    panel_split hc X t q (face H t e)
  rw [partition,rest,scatter,scatter,MX72.signed]
  simp_rw [hh,oriented_eq H X t q]
  rw [sum_add_distrib,←mul_sum]
  ring

theorem absdiff (hc : (y0 H:ℝ) ≤ cut H) (X t q : ℕ) :
    |(|MX72.signed H X t q (outside H)| - |rest H X t q|)| ≤
      |scatter H X t q (unit (y0 H) X)| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [link hc,sub_right_comm,sub_self,zero_sub,abs_neg]

theorem same_price (B Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |(|MX72.signed H X t q (outside H)| - |rest H X t q|)|) ≤ H / logScale H^Pwr := by
  filter_upwards [cut_ge,whole B Pwr] with H hc g
  intro X t Q hl hu hs ht
  exact (sum_le_sum (fun q _ => absdiff hc X t q)).trans (g hl hu hs ht)
end MX78
