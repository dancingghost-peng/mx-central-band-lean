import Pair23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open ArithmeticFunction

theorem sieve23 {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (∑ s ∈ r.divisors, if s ∣ k then (moebius s:ℂ) else 0) =
        if k.Coprime r then 1 else 0 := by
  rw [← sum_filter]
  have he : (r.divisors.filter (fun s => s ∣ k)) = (k.gcd r).divisors := by
    ext s
    have hg : k.gcd r ≠ 0 := (Nat.gcd_pos_of_pos_right k hr).ne'
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hg,hr.ne',ne_eq,not_false_eq_true,
      and_comm,true_and]
  rw [he]
  have h := congrArg (fun a : ArithmeticFunction ℤ => a (k.gcd r)) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun x : ℤ => (x:ℂ)) h
  simpa [Nat.coprime_iff_gcd_eq_one] using h'

theorem level23 {P r : ℕ} (hp : 0 < P) (hr : 0 < r) (K : Finset ℕ)
    (hk : ∀ k ∈ K, 0 < k) (f : ℕ → ℂ) :
    (∑ k ∈ K, if k.Coprime r then f (k*P) else 0) =
    ∑ s ∈ r.divisors, (moebius s:ℂ) *
      ∑ c ∈ K.image (·*P), if 0 < c ∧ s*P ∣ c then f c else 0 := by
  have hi : Set.InjOn (fun k : ℕ => k*P) (K : Set ℕ) := by
    intro k _ k' _ he
    exact Nat.eq_of_mul_eq_mul_right hp he
  simp_rw [sum_image hi,mul_sum]
  rw [sum_comm (s:=r.divisors)]
  apply sum_congr rfl
  intro k h
  have hgt := Nat.mul_pos (hk k h) hp
  have hd (s : ℕ) : (s*P ∣ k*P) ↔ s ∣ k := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,Nat.eq_of_mul_eq_mul_right hp (by rw [ha];ring)⟩
    · exact fun h' => Nat.mul_dvd_mul h' (dvd_refl P)
  have he := congrArg (fun x : ℂ => x * f (k*P)) (sieve23 hr k)
  simpa only [hgt,true_and,hd,sum_mul,ite_mul,zero_mul,one_mul,mul_ite,mul_zero] using he.symm
end MX19
