import Linear70
import Drift70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

variable {i : Shape} {F : Finset UVJ}

def shortModes (H : ℕ) (i : Shape) (d : ℕ) := (MX49.frequencies (freq H i d)).erase 0
def residual (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ c ∈ bandPrimes X (poly H 1200), ∑ h ∈ shortModes H i d, centralMode F i X d c h

theorem formula (H X d : ℕ) (i : Shape) (F : Finset UVJ) :
    residual H X d i F =
    ∑ c ∈ bandPrimes X (poly H 1200), ∑ q ∈ MX69.modSet X d,
      ((Qs d).val q:ℂ) * middle F c q
        (fun y => MX19.partialHigh X q y i.m.test (MX49.frequencies (freq H i d))) := by
  apply sum_congr rfl
  intro c _
  rw [← finite_sum]
  apply sum_congr rfl
  intro q _
  congr 2
  funext y
  have h₀ (S : Finset ℤ) : S.erase 0 = S.filter (fun h => h ≠ 0) := by
    ext; simp [and_comm]
  simp only [MX19.partialHigh,shortModes,h₀,atom]
  rw [sum_filter]
  apply sum_congr rfl
  intro h _
  by_cases hz : h = 0 <;> simp [hz]

theorem mid70 (f : Frame H i d) (p : MX52A.Prep H MX52.order) (hc : F.card ≤ H)
    (hl : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) :
    ‖MX69.collect H X d i F middle - residual H X d i F‖ ≤ 1 := by
  have hp := zero_lt_one.trans f.h
  have ha : 0 ≤ MX52A.firstLoss H := by unfold MX52A.firstLoss; positivity
  have hq : (MX69.modSet X d).card ≤ 5*H := by
    have hq₀ := (Qs d).pos
    have ht : (MX69.modSet X d).card ≤ 5*(Qs d).n :=
      (card_filter_le ..).trans (by rw [MX48.Scale.span,Nat.card_Icc];omega)
    exact ht.trans (Nat.mul_le_mul_left 5 (qtop f))
  have hs := cardC (X:=X) hl f.h.le hL
  rw [formula]
  apply le_trans (b:= ((bandPrimes X (poly H 1200)).card:ℝ)*
    ((MX69.modSet X d).card*(7*(H:ℝ)^3*MX52A.firstLoss H)))
  · refine fifo _ fun c _ => fifo _ fun q hq' => ?_
    exact row_drift f p hc c hq'
  have hq' : ((MX69.modSet X d).card:ℝ) ≤ 5*H := by exact_mod_cast hq
  apply le_trans (b:=(H:ℝ)*(5*H*(7*(H:ℝ)^3*MX52A.firstLoss H)))
  · gcongr
  rw [MX52A.firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh : (4:ℝ) ≤ H := by exact_mod_cast f.big
  have h : (35:ℝ) ≤ (H:ℝ)^35 := (show (35:ℝ) ≤ 4^35 by norm_num).trans (by gcongr)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (H:ℝ)^5)]
end MX70
