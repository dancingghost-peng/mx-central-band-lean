import Short65
open Finset
noncomputable section
namespace MX65
open Real
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Positive gaps only. This is used both for the shifted short prime
differences and for the off-diagonal Gram kernel. -/
theorem gcdGaps (K m : ℕ) (hm : 0 < m) :
    ∑ h ∈ Ioc 0 K, h.gcd m ≤ m.divisors.card*K := by
  calc
    _ ≤ ∑ h ∈ Ioc 0 K, ∑ d ∈ m.divisors, if d ∣ h then d else 0 := by
      apply sum_le_sum
      intro h _
      have ht : h.gcd m ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h m,hm.ne'⟩
      exact (show h.gcd m ≤ if h.gcd m ∣ h then h.gcd m else 0 by
        rw [if_pos (Nat.gcd_dvd_left h m)]).trans
        (single_le_sum (f:=fun d => if d ∣ h then d else 0) (fun _ _ => Nat.zero_le _) ht)
    _ ≤ ∑ _d ∈ m.divisors, K := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [←sum_filter,sum_const,smul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      exact Nat.div_mul_le_self K d
    _ = _ := by rw [sum_const,smul_eq_mul]

/-- A general finite push-forward estimate. Multiplicity is counted
before taking the absolute value. -/
theorem energy65 {ι κ : Type} (P : Finset ι) (T : Finset κ) (f : ι → κ)
    (w : ι → ℂ) (hw : ∀ i ∈ P, ‖w i‖ ≤ 1) {D : ℝ} (hd : 0 ≤ D)
    (hm : ∀ k ∈ T, ((P.filter fun i => f i=k).card:ℝ) ≤ D) :
    ∑ k ∈ T, ‖∑ i ∈ P with f i=k, w i‖^2 ≤ D*P.card := by
  let E := P.filter fun i => f i ∈ T
  have hp (k : κ) (hk : k ∈ T) : (P.filter fun i => f i=k) = E.filter (fun i => f i=k) := by
    ext i
    simp only [E,mem_filter]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨⟨h,hk⟩,rfl⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have he : ∑ k ∈ T, ((P.filter fun i => f i=k).card:ℝ) ≤ P.card := by
    have h := sum_fiberwise_of_maps_to (s:=E) (t:=T) (g:=f)
      (fun i hi => (mem_filter.mp hi).2) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    apply le_trans _ (Nat.cast_le.mpr (card_le_card (filter_subset _ _ : E ⊆ P)))
    rw [←h]
    exact le_of_eq (sum_congr rfl fun k hk => by rw [hp k hk])
  apply le_trans _ (mul_le_mul_of_nonneg_left he hd)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  let S := P.filter fun i => f i=k
  have hb : ‖∑ i ∈ S, w i‖ ≤ (S.card:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s:=S) (f:=fun i => ‖w i‖) (g:=fun _ => (1:ℝ))
      (fun i hi => hw i (mem_filter.mp hi).1)
  rw [sq]
  exact mul_le_mul (hb.trans (hm k hk)) hb (norm_nonneg _) hd

theorem twist65 {b N R : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ N) (hr : 1 ≤ R)
    (h : b ≤ N^4*R) : b^(7/32:ℝ)*(1/b+1/N) ≤ 1+R := by
  have hp : 0 < b := by linarith
  have hN : 0 < N := by linarith
  have hR : 0 < R := by linarith
  have h₁ : b^(7/32:ℝ) ≤ b := Real.rpow_le_self_of_one_le hb (by norm_num)
  have h₂ : b^(7/32:ℝ) ≤ N*R := by
    apply (Real.rpow_le_rpow hp.le h (by norm_num : (0:ℝ) ≤ 7/32)).trans
    rw [Real.mul_rpow (by positivity) hR.le,←Real.rpow_natCast_mul hN.le]
    apply mul_le_mul (Real.rpow_le_self_of_one_le hn (by norm_num))
      (Real.rpow_le_self_of_one_le hr (by norm_num)) (by positivity) hN.le
  rw [mul_add,←mul_div_assoc,←mul_div_assoc,mul_one]
  exact add_le_add ((div_le_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hN).mpr (by linarith))

theorem weighted65 {N R A : ℝ} (hn : 1 ≤ N) (hr : 1 ≤ R) (ha : 0 ≤ A)
    (E : ℕ → ℝ) (S : Finset ℕ) (hh : ∀ b ∈ S, 1 ≤ (b:ℝ) ∧ (b:ℝ) ≤ N^4*R)
    (he : ∀ b ∈ S, E b ≤ A*N^6*(1/b+1/N)) :
    (∑ b ∈ S, (b:ℝ)^(7/32:ℝ) * E b) ≤ S.card*(A*N^6*(1+R)) := by
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun b hb => ?_
  apply (mul_le_mul_of_nonneg_left (he b hb) (by positivity : 0 ≤ (b:ℝ)^(7/32:ℝ))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (twist65 (hh b hb).1 hn hr (hh b hb).2) (by positivity)
end MX65
