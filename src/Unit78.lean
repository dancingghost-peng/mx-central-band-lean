import Trunc78
import Recover78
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

theorem twoBills (hp : MX53.Room H) (hg : 1+MX53.B ≤ logScale H) (A : ℝ) :
    (H:ℝ)/logScale H^(A+1) + MX53.B*((H:ℝ)/logScale H^(A+1)) ≤ H/logScale H^A := by
  have hl := hp.pos
  rw [Real.rpow_add hl,Real.rpow_one,←div_div,←mul_div_assoc,←add_div,div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (H:ℝ)/logScale H^A)]

theorem unit_price (B Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {e : Ax} {x : Four}
    {Q : Finset ℕ} {l u : Four → ℕ}, H ≤ X → X < 2*H → Q ⊆ moduli H X B →
    t ≤ H/2 → x ∈ active55 H t e → MX72.Far H (breadth H) x.v → Safe (J H X t e) X l u →
    cost (J H X t e) l u X Q (unit (y0 H) X) ≤ H / logScale H^Pwr := by
  filter_upwards [MX53.room53,low_bound B (Pwr+1),tax_table (Pwr+1),
    MX76.grow76.eventually (eventually_ge_atTop (1+MX53.B))] with H h hf hr hg
  intro X t e x Q l u hl hu hs ht hx hv hw
  have hq : Q ⊆ Icc 1 X := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp (hs hq)).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hm := (cost_lost h (MX77.cols ht X e).2 hw Q (y0 H)).trans
    (mul_le_mul_of_nonneg_left (hr hl hu hq) (by unfold MX53.B;positivity))
  apply le_trans _ ((add_le_add (hf hl hu hs ht hx hv hw) hm).trans (twoBills h hg Pwr))
  rw [cost,cost,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  have he := grid_plus (J H X t e) l u X q (unit (y0 H) X) (missing (y0 H) X)
  have hd : (fun v => unit (y0 H) X v + missing (y0 H) X v) = delta (y0 H) :=
    funext (fun v => (m_sub ..).symm)
  rw [hd] at he
  have hs := abs_sub (grid (J H X t e) l u X q (delta (y0 H)))
    (grid (J H X t e) l u X q (missing (y0 H) X))
  rw [he,add_sub_cancel_right] at hs
  rwa [he]
end MX78
