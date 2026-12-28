import Regroup24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {P x M L : ℕ}
theorem gcd_sum (S : Finset ℕ) (hp : 0 < P) (hx : 0 < x) (hc : P.Coprime x)
    (hs : ∀ c ∈ S, 0 < c ∧ c < 2^L ∧ P ∣ c) :
    (∑ c ∈ S, (c.gcd x:ℝ)/c) ≤ L * (2*(x.divisors.card:ℝ)/P) := by
  have hlog : ∀ c ∈ S, Nat.log 2 c ∈ range L :=
    fun c h => mem_range.mpr (Nat.log_lt_of_lt_pow (hs c h).1.ne' (hs c h).2.1)
  rw [← sum_fiberwise_of_maps_to hlog (fun c => (c.gcd x:ℝ)/c)]
  apply le_trans (b:=∑ _i ∈ range L, 2*(x.divisors.card:ℝ)/P)
  · apply sum_le_sum
    intro i _
    apply dyadic_weight (M:=2^i) (by positivity) hp hx hc
    intro c he
    obtain ⟨hh,rfl⟩ := mem_filter.mp he
    have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    rw [pow_succ'] at hv
    exact ⟨Nat.pow_log_le_self _ (hs c hh).1.ne', hv.le, (hs c hh).2.2⟩
  · simp

theorem tau_c {c : ℕ} (hc : 0 < c) : (c.divisors.card:ℝ) ≤ c := by
  have he : c.divisors ⊆ Icc 1 c := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hc (Nat.mem_divisors.mp hd).1⟩
  exact_mod_cast (card_le_card he).trans (by simp)

theorem sqrt_gcd (c : ℕ) (hx : 0 < x) : Real.sqrt (c.gcd x : ℝ) ≤ c.gcd x := by
  have hu : 1 ≤ (c.gcd x:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right c hx
  exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)

theorem bridge {G x c K : ℝ} (hx : 0 < x) (hc : 0 < c) (hG : 0 ≤ G)
    (hk : K ≤ G) (hk' : K ≤ (x/c)^7*G) :
    Real.sqrt c * K ≤ Real.sqrt x * G := by
  rcases le_total c x with h|h
  · exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) hG)
  have he := div_le_one_of_le₀ h hc.le
  have h₁ : (x/c)^7 ≤ Real.sqrt (x/c) := by
    apply le_trans (b:=x/c)
    · simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ x/c) he (by decide : 1 ≤ 7)
    exact Real.le_sqrt_of_sq_le (by nlinarith [show 0 ≤ x/c by positivity])
  apply (mul_le_mul_of_nonneg_left (hk'.trans (mul_le_mul_of_nonneg_right h₁ hG)) (by positivity)).trans
  rw [Real.sqrt_div hx.le,← mul_assoc,mul_div_cancel₀ _ (by positivity : Real.sqrt c ≠ 0)]

theorem far_scalar {x c : ℝ} (hx : 0 < x) (hc : 1 ≤ c) (h : x^2 ≤ c) :
    c*(x/c)^7 ≤ 1/c^2 := by
  have he : x^7 ≤ c^4 := by
    have hx' : x ≤ c := by nlinarith
    calc
      _ = (x^2)^3*x := by ring
      _ ≤ c^3*c := by gcongr
      _ = c^4 := by ring
  have : 0 < c := by linarith
  field_simp
  exact he

end Estimate
end MX19
