import Toll54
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

/-- Prime intervals only. This is an ordinary consequence of Siegel-Walfisz. -/
def PrimeIntervals := ∀ᶠ H : ℕ in atTop, ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ (logScale H)^400 →
    ∀ χ ∈ prim d, ∀ l u : ℕ, MX48.cut H < (l:ℝ) → l ≤ u → u ≤ 25*H →
    ‖∑ p ∈ (Icc l u).filter Nat.Prime, χ p‖ ≤ (u:ℝ)/(logScale H)^405

theorem exclude (p : PrimeIntervals) : SW := by
  filter_upwards [p,room53,MX50.divs] with H hs a hd
  intro d h₂ hu χ hχ E he he' l u hl h₁ h₃
  let S := (Icc l u).filter Nat.Prime
  have hi : S.filter (fun x => ¬x.Coprime E) ⊆ E.divisors := by
    intro x h
    obtain ⟨hx,hn⟩ := mem_filter.mp h
    exact Nat.mem_divisors.mpr ⟨not_not.mp (mt (mem_filter.mp hx).2.coprime_iff_not_dvd.mpr hn),he.ne'⟩
  have hH : 10 ≤ H := by exact_mod_cast (high_room a).2.1
  have hb : E ≤ H^8 := he'.trans (by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 4 ≤ 8))
    rw [show H^4=H^2*H^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith))
  have he₁ : ‖∑ x ∈ S.filter (fun x => ¬x.Coprime E), χ x‖ ≤ T H := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun (x : ℕ) _ => χ.norm_le_one (x:ZMod d)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hi)).trans (hd E hb)
  have he₂ := sum_filter_add_sum_filter_not S (fun x => x.Coprime E) (fun x => χ (x:ZMod d))
  unfold S at he₂
  rw [filter_filter] at he₂
  rw [eq_sub_of_add_eq he₂]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hs d h₂ hu χ hχ l u hl h₁ h₃) he₁).trans
  have hp := a.pos
  have ht := tlarge a
  have hv : T H*(logScale H)^405 ≤ (u:ℝ) := by
    apply le_trans _ ((hl.trans_le (Nat.cast_le.mpr h₁)).le)
    have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    calc
      _ ≤ T H*((T H)^2) := by
        have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (logScale H)^400) a.drift 2
        rw [←pow_mul] at hn
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ a.oneL (by decide : 405 ≤ 400*2)).trans hn)
          (by linarith)
      _ = (H:ℝ)^((1/10000:ℝ)*3) := by
        rw [←pow_succ',T,←rpow_mul_natCast (Nat.cast_nonneg _)]
        norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hh (by norm_num)
  rw [show (u:ℝ)/(logScale H)^404 = u*logScale H/(logScale H)^405 by field_simp,
    div_add' _ _ _ (by positivity : (logScale H)^405 ≠ 0),
    div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [a.large,Nat.cast_nonneg (α:=ℝ) u]

end MX54
