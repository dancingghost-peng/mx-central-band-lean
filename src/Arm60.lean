import Marks60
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
open ArithmeticFunction
def accept (r : ℤ) (c X : ℕ) (z : ℤ) :=
  r*c ∣ z ∧ (z/(r*c)).natAbs.Coprime (c*X)

def tooth (r : ℤ) (c : ℕ) (z : ℤ) (a : ℕ × ℕ) :=
  if r*((c*a.1*a.2:ℕ):ℤ) ∣ z then (moebius a.1:ℂ)*(moebius a.2:ℂ) else 0

theorem teeth {r z : ℤ} {c X : ℕ} (hr : r ≠ 0) (hc : 0 < c) (hx : 0 < X) (h : c.Coprime X) :
    ∑ a ∈ c.divisors ×ˢ X.divisors, tooth r c z a = if accept r c X z then 1 else 0 := by
  by_cases hz : r*c ∣ z
  · let q := z/(r*c)
    have ha : r*c ≠ 0 := mul_ne_zero hr (by positivity)
    have he : z=r*c*q := (Int.mul_ediv_cancel' hz).symm
    have hw (d u : ℕ) (hd : d ∈ c.divisors) (hu : u ∈ X.divisors) :
        tooth r c z (d,u) = (if d ∣ q.natAbs then (moebius d:ℂ) else 0)*
          (if u ∣ q.natAbs then (moebius u:ℂ) else 0) := by
      have e := (h.of_dvd_left (Nat.mem_divisors.mp hd).1).of_dvd_right (Nat.mem_divisors.mp hu).1
      have g : r*((c*d*u:ℕ):ℤ) ∣ z ↔ d ∣ q.natAbs ∧ u ∣ q.natAbs := by
        rw [he,mul_assoc,Nat.cast_mul,←mul_assoc,mul_dvd_mul_iff_left ha,
          ←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,←e.lcm_eq_mul,Nat.lcm_dvd_iff]
      simp only [tooth,g]
      by_cases h₁ : d ∣ q.natAbs <;> by_cases h₂ : u ∣ q.natAbs <;> simp [h₁,h₂]
    rw [sum_product]
    calc
      _ = (∑ d ∈ c.divisors, if d ∣ q.natAbs then (moebius d:ℂ) else 0)*
          (∑ u ∈ X.divisors, if u ∣ q.natAbs then (moebius u:ℂ) else 0) := by
            rw [sum_mul];apply sum_congr rfl;intro d hd
            rw [mul_sum];exact sum_congr rfl (fun u hu => hw d u hd hu)
      _ = _ := by
        rw [sieve23 hc,sieve23 hx,accept,Nat.coprime_mul_iff_right]
        simp only [show z/(r*c)=q from rfl]
        split_ifs <;> first | norm_num;done | exfalso;tauto
  · rw [if_neg (fun ha => hz ha.1)]
    exact sum_eq_zero (fun a _ => if_neg (fun he => hz
      ((show r*(c:ℤ) ∣ r*((c*a.1*a.2:ℕ):ℤ) by push_cast;exact mul_dvd_mul_left _ ((dvd_mul_right ..).trans (dvd_mul_right ..))).trans he)))

end MX60
