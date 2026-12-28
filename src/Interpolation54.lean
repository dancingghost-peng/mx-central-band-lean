import Size54
import Distances54
import Transform54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

variable {g : ℝ → ℂ} {n Q l : ℕ}
theorem coefficients {D : ℝ} (hg : SmoothOne g D) (hd : 0 ≤ D) (hq : 0 < Q)
    (hn : 5*Q < n) (hl : 0 < l) (j : ℕ) :
    ‖cf Q l n g j‖ ≤ chargeD D (nearInt n (l*j%n)) := by
  have hp : 0 < n := by omega
  rw [cf,norm_div,Complex.norm_natCast]
  have ht : l*j%n < n := Nat.mod_lt _ hp
  by_cases hz : l*j%n = 0
  · simp only [hz,nearInt,min_eq_left (Nat.zero_le _),chargeD,ite_true]
    rw [div_le_iff₀ (by positivity),mul_comm D]
    apply (norm_sum_le _ _).trans
    have hc : (block Q).card ≤ n := (card_le_card (show block Q ⊆ range n by
      intro r hr; exact mem_range.mpr ((mem_Icc.mp hr).2.trans_lt hn))).trans (card_range n).le
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd)
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro r hr
    split
    · rw [norm_mul,expo,Circle.norm_coe,mul_one]
      exact (hg.2 _ ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
        (by exact_mod_cast (mem_Icc.mp hr).2)⟩).1
    simpa only [norm_zero] using hd
  have hm : 0 < nearInt n (l*j%n) := by unfold nearInt;omega
  rw [chargeD,if_neg hm.ne',←div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := (mul_le_mul_of_nonneg_right (denom hp hz)
    (norm_nonneg (slice Q l n j g (block Q)))).trans (abel_block hg hd hq hl n j)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm] at he
  exact he

theorem interpolate (a : Room H) (hq : 0 < Q) (hn : 5*Q < n) (hu : n ≤ 25*H) :
    Stage H n Q := by
  intro l hl g hg
  by_cases hc : l.Coprime n
  · have hp : 0 < n := by omega
    have hd := zero_le_one.trans (tlarge a)
    refine ⟨cf Q l n g,?_,fun q h => inversion hn _ g (mem_range.mp (mem_filter.mp h).1)⟩
    apply (sum_le_sum fun j _ => coefficients hg hd hq hn hl j).trans
    apply (spacing hp hc hd).trans
    have hu' : 1+log n ≤ (logScale H)^2 :=
      (add_le_add le_rfl (log_le_log (by positivity) (by exact_mod_cast hu :
        (n:ℝ) ≤ 25*H))).trans a.scale
    have hh : 2+28*(1+log n) ≤ T H := by
      apply le_trans _ a.drift
      apply le_trans _ (pow_le_pow_right₀ a.oneL (by decide : 3 ≤ 400))
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left a.large (sq_nonneg (logScale H)),one_le_pow₀ a.oneL (n:=2)]
    linarith only [mul_le_mul_of_nonneg_right hh hd]
  refine ⟨fun _ => 0,by simp only [norm_zero,sum_const_zero];positivity,?_⟩
  intro q h
  have he : ¬l ∣ q := fun hq' => hc ((mem_filter.mp h).2.of_dvd_left hq')
  simp [he]

theorem interpolation : Interpolation := by
  filter_upwards [room53] with H a
  exact fun _ _ hq hn h => interpolate a hq hn h

end MX54
