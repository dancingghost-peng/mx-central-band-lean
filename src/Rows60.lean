import Tape60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace Tape
variable (t : Tape H Q K f z ι)

theorem points :
    (Fintype.card t.Pt:ℝ) ≤ (H:ℝ)^50 := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast t.hh
  have hp := zero_lt_one.trans_le hh
  have hk (y : t.Line) : ((t.s y.1).good.card:ℝ) ≤ (H:ℝ)^4 := by
    apply le_trans _ (t.len y.1).span
    have h : (t.s y.1).good.card ≤ 5*(t.s y.1).K.n := by
      apply le_trans (card_filter_le ..)
      rw [MX48.Scale.span,Nat.card_Icc]
      have := (t.s y.1).K.pos
      omega
    exact_mod_cast h
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  apply (sum_le_sum (s:=univ) (fun y _ => hk y)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right t.line_count (by positivity)).trans
  have ht : T H ≤ (H:ℝ) := by
    unfold T;simpa using rpow_le_rpow_of_exponent_le hh (by unfold eps;norm_num : eps ≤ 1)
  have hz : (H:ℝ)^z ≤ H := by simpa using rpow_le_rpow_of_exponent_le hh t.zmax
  have hf : (H:ℝ)^f ≤ H := by
    simpa using rpow_le_rpow_of_exponent_le hh (show f ≤ 1 by linarith [t.upper])
  apply le_trans (b:=(H:ℝ)^3*(H:ℝ)^2*(H:ℝ)^2*(H:ℝ)^4)
  · gcongr
  rw [←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ hh (by decide)

variable [Nonempty t.Pt]
def rows : Rows H where
  I := univ.image (enc (ι:=t.Pt))
  v := fun i => t.point (dec i)
  w := fun i => t.wt (dec i)
  weight := fun _ _ => (t.weight _).trans (one_le_pow₀ (by exact_mod_cast t.hh : 1 ≤ (H:ℝ)))
  card := (Nat.cast_le.mpr card_image_le).trans (by rw [card_univ];exact t.points)
  center := by
    intro i _
    change (0:ℤ) ∈ both ((t.s (dec (ι:=t.Pt) i).1.1).cut H)
    rw [both,mem_Icc];omega

theorem full_eq : t.rows.full = t.sum := by
  unfold Rows.full rows Tape.sum
  rw [sum_image enc_inj.injOn]
  simp only [dec_enc]

def key (i : ℕ) := enc (dec (ι:=t.Pt) i).1

theorem rows_mem {i : ℕ} (hi : i ∈ t.rows.I) : enc (dec (ι:=t.Pt) i) = i := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  rw [dec_enc]

end Tape

end MX60
