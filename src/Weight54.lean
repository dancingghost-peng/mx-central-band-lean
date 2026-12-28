import Harmonic54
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
open MX52 MX52A

open ArithmeticFunction
variable {n m Q : ℕ} {z : ℤ}

def mix (m n q : ℕ) (u : ℂ) := if n.Coprime q ∧ m.Coprime q then (q:ℂ)/q.totient*u else 0

theorem costs {q Y : ℕ} (hm : 0 < m) (h : 0 < q) (hy : q ≤ Y) (f : ℂ) :
    mix m n q f =
      ∑ d ∈ radicals Y, ∑ a ∈ m.divisors, (1/(d.totient:ℂ))*(moebius a:ℂ)*
      (if q.Coprime n ∧ Nat.lcm d a ∣ q then f else 0) := by
  have he : (q:ℂ)/q.totient = ∑ d ∈ radicals Y, if d ∣ q then 1/(d.totient:ℂ) else 0 := by
    simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal (euler h hy)
  calc
    _ = ((q:ℂ)/q.totient * (if q.Coprime m then (1:ℂ) else 0)) *
        (if q.Coprime n then f else 0) := by
      simp only [mix, Nat.coprime_comm (n:=n) (m:=q), Nat.coprime_comm (n:=m) (m:=q)]
      simp only [ite_and,ite_mul,mul_ite,mul_one,zero_mul,mul_zero]
    _ = _ := by
      rw [he,←sieve23 hm q,sum_mul_sum,sum_mul]
      apply sum_congr rfl
      intro d _
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      by_cases ha : a ∣ q <;> by_cases hd : d ∣ q <;> by_cases hc : q.Coprime n <;>
        simp [Nat.lcm_dvd_iff,ha,hd,hc]

theorem weighted (w : Spec.Weil42) (st : Stage H n Q) (hn : 5*Q < n) (hq : 0 < Q)
    (hz : n.Coprime z.natAbs) (ht : tau n ≤ T H) (hm : 0 < m) (hu : tau m ≤ T H)
    (hc : (1+Real.log ↑(5*Q))^2 ≤ T H)
    {g : ℝ → ℂ} (hg : SmoothOne g (T H)) :
    ‖∑ q ∈ block Q, mix m n q (g (q/(Q:ℝ))*eInv n z q)‖ ≤ T H^5*√n := by
  let f (q : ℕ) := g (q/(Q:ℝ))*eInv n z q
  let A := radicals (5*Q)
  let S (d a : ℕ) := ∑ q ∈ block Q, if q.Coprime n ∧ Nat.lcm d a ∣ q then f q else 0
  have he : (∑ q ∈ block Q, mix m n q (f q)) =
      ∑ d ∈ A, (1/(d.totient:ℂ)) * ∑ a ∈ m.divisors, (moebius a:ℂ)*S d a := by
    simp only [S,mul_sum,←mul_assoc]
    rw [sum_comm (s:=A)]
    simp_rw [sum_comm (s:=A) (t:=block Q)]
    rw [sum_comm (s:=m.divisors)]
    apply sum_congr rfl
    intro q hh
    have hv := mem_Icc.mp hh
    rw [sum_comm (s:=m.divisors)]
    exact costs hm (by omega) hv.2 _
  change ‖∑ q ∈ block Q, mix m n q (f q)‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  have hT : 0 ≤ T H := by unfold T;positivity
  apply le_trans (b:=(∑ d ∈ A, 1/(d.totient:ℝ)) * (tau m*(T H^3*√n)))
  · rw [sum_mul]
    apply sum_le_sum
    intro d hd
    rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    unfold tau
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro a ha
    have hl := (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mob_bound _)).trans
      (complete w st hn hz ht (Nat.lcm_pos hl (Nat.pos_of_mem_divisors ha)) hg)
  have hv : (∑ d ∈ A, 1/(d.totient:ℝ)) ≤ T H :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      ((totients (5*Q)).trans hc)
  exact (mul_le_mul hv (mul_le_mul_of_nonneg_right hu (by positivity)) (mul_nonneg (tn m)
    (by positivity)) hT).trans (by apply le_of_eq;ring)

end MX54
