import Change78
import Sieve78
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

variable {l u : Four → ℕ}
def coeff (Y : ℕ) (l u : Four → ℕ) (_q n : ℕ) (b : Four) (d : ℕ) :=
  if n / b.prod ∈ Ioc (l b) (u b) then c Y d else 0
theorem coeff_one (Y : ℕ) (l u : Four → ℕ) (q n : ℕ) (b : Four) (d : ℕ) :
    |coeff Y l u q n b d| ≤ 1 := by
  unfold coeff
  split
  · exact modest _ _
  simp

theorem tail_id (n Y D q : ℕ) (l u : Four → ℕ) (A : Finset Four) :
    along A l u n (high Y D) = MX77.rowTail A Y D n (coeff Y l u q n) := by
  unfold along MX77.rowTail
  apply sum_congr rfl
  intro b _
  unfold onGrid coeff
  split
  · rfl
  simp

theorem dual (hs : Safe A X l u) (Y D q : ℕ) :
    grid A l u X q (delta Y) = grid A l u X q (MX77.polynomial (c Y) D) +
      ∑ n ∈ Ico 1 X, MX77.rowTail A Y D n (coeff Y l u q n) * residue X q n := by
  have he (n : ℕ) := tail_id n Y D q l u A
  simp_rw [←he]
  rw [←change_grid hs,←grid_plus]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro v hv
  rw [truncate ((Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1) Y D]

def cost (A : Finset Four) (l u : Four → ℕ) (X : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ Q, |grid A l u X q f|
theorem low_bound (B Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {e : Ax} {x : Four}
    {Q : Finset ℕ} {l u : Four → ℕ}, H ≤ X → X < 2*H → Q ⊆ moduli H X B →
    t ≤ H/2 → x ∈ active55 H t e → MX72.Far H (breadth H) x.v → Safe (J H X t e) X l u →
    cost (J H X t e) l u X Q (delta (y0 H)) ≤ H / logScale H^Pwr := by
  filter_upwards [MX53.room53,MX77.free_table B (Pwr+1),MX77.signed_tail (Pwr+1)]
    with H h hf hr
  intro X t e x Q l u hl hu hs ht hx hv hw
  have hq : Q ⊆ Icc 1 X := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp (hs hq)).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hk := hf hs ht hx hv (c (y0 H)) (modest _) l u
  have hg := hr hl hu hq (MX77.cols ht X e).2 _ (coeff_one (y0 H) l u)
  apply le_trans (b:=H / logScale H^(Pwr+1) + H / logScale H^(Pwr+1))
  · apply le_trans _ (add_le_add hk hg)
    rw [freeCost,MX77.fullTail,←sum_add_distrib]
    apply sum_le_sum
    intro q _
    rw [dual hw _ (d0 H)]
    exact abs_add_le ..
  have hp := h.pos
  rw [Real.rpow_add hp,Real.rpow_one,←div_div]
  have hg : 2 ≤ logScale H := by linarith [h.large]
  rw [←add_div,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (H:ℝ) / logScale H^Pwr)]

end MX78
