import Frequencies
/-! Geometric side of the product moment. Finite packets permit truncation
    before passage to the analytic limit. -/
noncomputable section
open Finset
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- This version avoids floor factors in the subsequent real estimate. -/
theorem shell_real {r c d e a P T : ℤ} {D : ℕ} {S : Finset Point}
    (hP : 1 < P) (hc : P ∣ c) (hr : IsCoprime P r)
    (hd : IsCoprime P d) (he : IsCoprime P e)
    (hr0 : 0 < r) (hc0 : 0 < c)
    (hs : ∀ p ∈ S, Lift r c d e a p ∧ |p.u| ≤ T ∧ |p.v| ≤ T)
    (hD : ∀ m : ℤ, m ≠ 0 → |m| ≤ T^2 → m.natAbs.divisors.card ≤ D) :
    (S.card : ℝ) ≤ (D:ℝ) * (2 * (c.gcd d:ℝ)) *
      (2*(T:ℝ)^2 / ((r:ℝ)*c) + 1) := by
  have H := shell_count S T D hP hc hr hd he hr0 hc0 hs hD
  have pos := mul_pos hr0 hc0
  have h := Int.ediv_mul_le (2*T^2) pos.ne'
  have nn := Int.ediv_nonneg (show 0 ≤ 2*T^2 by positivity) pos.le
  have h' : (((2*T^2/(r*c)).toNat : ℕ):ℝ) ≤ 2*(T:ℝ)^2 / ((r:ℝ)*c) := by
    apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)*c)).mpr
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nn]
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left h' 1) (by positivity :
      0 ≤ (D:ℝ) * (2 * (c.gcd d:ℝ))))
  exact_mod_cast H

/-- The two scale estimates on T below are precisely what is used from
the Fourier integral. K is its nonnegative pointwise majorant, with
the prefactor Y²/c included. G carries the dyadic decay and derivative cost. -/
theorem packet {r c d e a P T : ℤ} {D : ℕ} {S : Finset Point}
    (hP : 1 < P) (hc : P ∣ c) (hr : IsCoprime P r)
    (hd : IsCoprime P d) (he : IsCoprime P e)
    (hr0 : 0 < r) (hc0 : 0 < c)
    (hs : ∀ p ∈ S, Lift r c d e a p ∧ |p.u| ≤ T ∧ |p.v| ≤ T)
    (hD : ∀ m : ℤ, m ≠ 0 → |m| ≤ T^2 → m.natAbs.divisors.card ≤ D)
    {K G Y Z : ℝ} (hK : 0 ≤ K)
    (hl : K * c ≤ G * Y^2)
    (ht : K * (T:ℝ)^2 ≤ G * (r:ℝ)^2 * Z * Y)
    (I : Point → ℝ) (hi : ∀ p ∈ S, I p ≤ K) :
    ∑ p ∈ S, I p ≤ 2 * D * (c.gcd d:ℝ) / c * G * (Y^2 + 2*r*Z*Y) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc0
  have hh := shell_real hP hc hr hd he hr0 hc0 hs hD
  calc
    _ ≤ S.card * K := by simpa using sum_le_card_nsmul S I K hi
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh hK).trans (by
      have h1 : (2*(T:ℝ)^2 / ((r:ℝ)*c) + 1)*K ≤ G*(Y^2 + 2*r*Z*Y)/c := by
        field_simp
        nlinarith only [ht, mul_le_mul_of_nonneg_right hl hr'.le]
      rw [mul_assoc ((D:ℝ) * (2 * (c.gcd d:ℝ)))]
      apply le_trans (mul_le_mul_of_nonneg_left h1 (by positivity :
        0 ≤ (D:ℝ) * (2 * (c.gcd d:ℝ))))
      exact le_of_eq (by ring))

/-- Summing the geometric packets costs A². The analytic trace identity,
its diagonal, the gcd sum and the packet estimates are separate inputs. -/
theorem trace_total {ι κ : Type} (s : Finset ι) (u : Finset κ)
    (off wt : ι → ι → κ → ℝ) {E diag C Y Z r P : ℝ}
    (ht : E ≤ diag + ∑ d ∈ s, ∑ e ∈ s, ∑ i ∈ u, off d e i)
    (hd : diag ≤ C*s.card*Y)
    (hm : ∀ d ∈ s, ∀ e ∈ s, ∀ i ∈ u, off d e i ≤ wt d e i * (Y^2+2*r*Z*Y))
    (hw : ∀ d ∈ s, ∀ e ∈ s, ∑ i ∈ u, wt d e i ≤ C/P)
    (hn : 0 ≤ Y^2+2*r*Z*Y) :
    E ≤ C * (s.card*Y + (s.card:ℝ)^2 / P * (Y^2+2*r*Z*Y)) := by
  have hp : ∀ d ∈ s, ∀ e ∈ s, ∑ i ∈ u, off d e i ≤ C/P*(Y^2+2*r*Z*Y) := by
    intro d hd' e he
    refine (sum_le_sum (hm d hd' e he)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hw d hd' e he) hn
  refine ht.trans ((add_le_add hd (sum_le_sum fun d h => sum_le_sum (hp d h))).trans ?_)
  simp only [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)
end MX18
