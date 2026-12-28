import Packets
open Finset
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Counts all multiples in a positive segment, allowing arbitrary thinning. -/
theorem multiples {S : Finset ℕ} {M Q : ℕ} (hq : 0 < Q)
    (hs : ∀ n ∈ S, 1 ≤ n ∧ n ≤ M ∧ Q ∣ n) : S.card * Q ≤ M := by
  have h : S.card ≤ (Icc 1 (M/Q)).card := by
    apply card_le_card_of_injOn (fun n => n/Q)
    · intro n hn
      obtain ⟨h1,h2,h3⟩ := hs n hn
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hq).mpr (by
        rw [one_mul]; exact Nat.le_of_dvd h1 h3),Nat.div_le_div_right h2⟩
    · intro a ha b hb hab
      have h := congrArg (fun n : ℕ => n * Q) hab
      dsimp only at h
      rwa [Nat.div_mul_cancel (hs a ha).2.2,Nat.div_mul_cancel (hs b hb).2.2] at h
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.le_div_iff_mul_le hq).mp h

/-- The s_0-dependence disappears without bounding each gcd by s_0. -/
theorem levels {S : Finset ℕ} {M P d : ℕ} (hp : 0 < P) (hd : 0 < d)
    (hc : P.Coprime d) (hs : ∀ c ∈ S, 1 ≤ c ∧ c ≤ M ∧ P ∣ c) :
    (∑ c ∈ S, c.gcd d) * P ≤ M * d.divisors.card := by
  have hg : ∀ c ∈ S, c.gcd d ∈ d.divisors :=
    fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hd.ne'⟩
  have he : ∑ c ∈ S, c.gcd d =
      ∑ v ∈ d.divisors, ∑ c ∈ S with c.gcd d = v, c.gcd d := by
    exact (sum_fiberwise_of_maps_to hg (fun c => Nat.gcd c d)).symm
  rw [he,sum_mul,mul_comm M, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  have hvd := (Nat.mem_divisors.mp hv).1
  have hv0 := Nat.pos_of_dvd_of_pos hvd hd
  have cp := hc.of_dvd_right hvd
  let S' := S.filter (fun c => c.gcd d = v)
  have eq : ∑ c ∈ S', c.gcd d = S'.card*v := by
    calc
      _ = ∑ _c ∈ S', v := sum_congr rfl fun c hh => (mem_filter.mp hh).2
      _ = _ := by simp
  rw [eq,mul_assoc]
  apply multiples (Nat.mul_pos hv0 hp)
  intro c hh
  obtain ⟨hcs,hcv⟩ := mem_filter.mp hh
  obtain ⟨h1,h2,h3⟩ := hs c hcs
  refine ⟨h1,h2,cp.symm.mul_dvd_of_dvd_of_dvd ?_ h3⟩
  rw [← hcv]; exact Nat.gcd_dvd_left _ _

theorem dyadic_weight {S : Finset ℕ} {M P d : ℕ} (hm : 0 < M) (hp : 0 < P)
    (hd : 0 < d) (hc : P.Coprime d)
    (hs : ∀ c ∈ S, M ≤ c ∧ c ≤ 2*M ∧ P ∣ c) :
    ∑ c ∈ S, ((c.gcd d:ℕ):ℝ)/c ≤ 2*(d.divisors.card:ℝ)/P := by
  have hlev := levels (S:=S) (M:=2*M) hp hd hc
    (fun c h => ⟨hm.trans_le (hs c h).1,(hs c h).2⟩)
  calc
    _ ≤ ∑ c ∈ S, ((c.gcd d:ℕ):ℝ)/M := by
      apply sum_le_sum
      intro c hh
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (hs c hh).1)
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show 2*(d.divisors.card:ℝ)*M = 2*M*(d.divisors.card:ℝ) by ring]
      exact_mod_cast hlev
end MX18
