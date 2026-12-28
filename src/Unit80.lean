import Mixed80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem marginal (hd : 0<d) (t : ℕ) :
    pre t (unit d) = ∑ a ∈ d.divisors, (moebius a:ℝ)*(↑(t/a):ℝ) := by
  simpa [pre,Nat.card_Icc] using mob hd t (fun _ => 1)

theorem count_unit (d : ℕ) : pre d (unit d) = (d.totient:ℝ) := by
  have h := initial d (unit d)
  have he : unit d d = unit d 0 := by simp [unit,Nat.coprime_iff_gcd_eq_one]
  rw [he] at h
  rw [add_right_cancel h]
  simp only [unit,show ∀ m, m.Coprime d ↔ d.Coprime m from fun _ => Nat.coprime_comm,
    ←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.totient_eq_card_coprime]

theorem unit_mean (hd : 0<d) :
    (d.totient:ℝ)/d = ∑ a ∈ d.divisors, (moebius a:ℝ)/(a:ℝ) := by
  rw [←count_unit,marginal hd,sum_div]
  apply sum_congr rfl
  intro a ha
  have ha' := Nat.pos_of_mem_divisors ha
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors ha) (by positivity)]
  field_simp

theorem unit_zero (hd : 0<d) : pre d (diffU d) = 0 := by
  simp only [pre,diffU,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel]
  change pre d (unit d) - _ = _
  rw [count_unit,mul_div_cancel₀ _ (by positivity),sub_self]

theorem floor_ratio (ha : 0<a) (t : ℕ) : |(↑(t/a):ℝ) - (t:ℝ)/a| ≤ 1 := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hh : (↑(t/a):ℝ) ≤ (t:ℝ)/a :=
    (le_div_iff₀ ha').mpr (by exact_mod_cast Nat.div_mul_le_self t a)
  have hu : (t:ℝ)/a < (↑(t/a):ℝ)+1 := by
    rw [div_lt_iff₀ ha',mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ t ha
  rw [abs_le];constructor <;> linarith

theorem pre_unit (hd : 0<d) (t : ℕ) : |pre t (diffU d)| ≤ tau d := by
  simp only [pre,diffU,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel]
  change |pre t (unit d) - _| ≤ _
  rw [marginal hd,unit_mean hd,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _a ∈ d.divisors, (1:ℝ))
  · apply sum_le_sum
    intro a ha
    rw [show (moebius a:ℝ)*↑(t/a) - (t:ℝ)*((moebius a:ℝ)/a) =
      (moebius a:ℝ)*(↑(t/a) - (t:ℝ)/a) by ring,abs_mul]
    exact mul_le_one₀ (mu_le a) (abs_nonneg _) (floor_ratio (Nat.pos_of_mem_divisors ha) t)
  simp [tau]

end MX80

