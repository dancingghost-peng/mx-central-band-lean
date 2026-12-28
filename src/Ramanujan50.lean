import Character50
import Translate25
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open ArithmeticFunction
theorem ram_formula {c : ℕ} (hc : 0 < c) (n : ℤ) :
    signedKl n 0 c =
      ∑ t ∈ c.divisors, if t ∣ n.natAbs then (moebius (c/t):ℂ)*t else 0 := by
  let f := fun z : ℕ => (𝐞 ((n:ℝ)*z/c):ℂ)
  have he (z : ℕ) : (if z.Coprime c then f z else 0) =
      ∑ s ∈ c.divisors, (moebius s:ℂ) * (if s ∣ z then f z else 0) := by
    simpa only [sum_mul,ite_mul,mul_ite,zero_mul,mul_zero,one_mul] using
      (congrArg (fun w : ℂ => w*f z) (sieve23 hc z)).symm
  rw [signedKl,unitsK,sum_filter]
  simp only [Int.cast_zero,zero_mul,add_zero]
  change (∑ z ∈ range c, if z.Coprime c then f z else 0) = _
  simp_rw [he]
  rw [sum_comm]
  apply sum_bij (fun s _ => c/s)
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hs).1,hc.ne'⟩
  · intro s hs t ht h
    rw [← Nat.div_div_self (Nat.mem_divisors.mp hs).1 hc.ne',h,
      Nat.div_div_self (Nat.mem_divisors.mp ht).1 hc.ne']
  · intro t ht
    have hd := (Nat.mem_divisors.mp ht).1
    exact ⟨_,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hc.ne'⟩,Nat.div_div_self hd hc.ne'⟩
  · intro s hs
    have hd := (Nat.mem_divisors.mp hs).1
    unfold f
    rw [← mul_sum,subchar hc hd,Nat.div_div_self hd hc.ne',mul_ite,mul_zero]

theorem ram_major {n : ℤ} {k P : ℕ} (hk : 0 < k) (hp : 0 < P) (hn : 0 < n.natAbs)
    (hc : P.Coprime n.natAbs) :
    ‖signedKl n 0 (k*P)‖ ≤ ∑ t ∈ n.natAbs.divisors, if t ∣ k then (t:ℝ) else 0 := by
  rw [ram_formula (Nat.mul_pos hk hp),← sum_filter,← sum_filter]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ t ∈ (k*P).divisors.filter (· ∣ n.natAbs), (t:ℝ))
  · apply sum_le_sum
    intro t _
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (mob_bound _)
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro t ht
    obtain ⟨hs,hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,
      (hc.symm.of_dvd_left hd).dvd_of_dvd_mul_right (Nat.mem_divisors.mp hs).1⟩

theorem multiples (S : Finset ℕ) {M : ℕ} (hs : ∀ k ∈ S, 0 < k ∧ k ≤ M) (t : ℕ) :
    (∑ k ∈ S, if t ∣ k then (t:ℝ) else 0) ≤ M := by
  have hu : #(S.filter (t ∣ ·)) ≤ M/t := by
    rw [← Nat.card_multiples]
    apply card_le_card_of_injOn (fun k => k-1)
    · intro k hk
      obtain ⟨hm,hv⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := hs _ hm
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by rwa [Nat.sub_add_cancel hl]⟩
    · intro k hk l hl e
      have := (hs k (mem_filter.mp hk).1).1
      have := (hs l (mem_filter.mp hl).1).1
      dsimp at e
      omega
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right t hu).trans (Nat.div_mul_le_self M t)

theorem ram_sum {n : ℤ} {P M : ℕ} (S : Finset ℕ) (hs : ∀ k ∈ S, 0 < k ∧ k ≤ M)
    (hp : 0 < P) (hn : 0 < n.natAbs) (hc : P.Coprime n.natAbs) :
    ∑ k ∈ S, ‖signedKl n 0 (k*P)‖ ≤ M*(n.natAbs.divisors.card:ℝ) := by
  apply le_trans (sum_le_sum (s:=S) fun k hk => ram_major (hs k hk).1 hp hn hc)
  rw [sum_comm]
  exact (sum_le_sum (fun t _ => multiples S hs t)).trans (by simp [mul_comm])
end MX50
