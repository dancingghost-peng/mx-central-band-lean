import Setup
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace MX18
set_option autoImplicit false

/-- Hecke inversion on the good part g of the common index.
Let X₁ = M*g and d₁ = N*g. The forward relation is parametrized by
the complementary divisor i. No Möbius factors at bad primes. -/
theorem hecke_inverse {R : Type} [CommRing R] (L : ℕ → R) {g M N : ℕ}
    (hg : 0 < g)
    (rel : ∀ k : ℕ, k ∣ g →
      L (M*k)*L (N*k) = ∑ i ∈ k.divisors, L ((M*i)*(N*i))) :
    L ((M*g)*(N*g)) = ∑ v ∈ g.divisorsAntidiagonal,
      (moebius v.1 : R) * (L (M*v.2)*L (N*v.2)) := by
  symm
  exact (sum_eq_iff_sum_mul_moebius_eq_on
    (f:=fun i => L ((M*i)*(N*i))) (g:=fun i => L (M*i)*L (N*i))
    {n : ℕ | n ∣ g} (fun _ _ h₁ h₂ => h₁.trans h₂)).mp
      (fun k _ hk => (rel k hk).symm) g hg (dvd_refl _)

/-- Cauchy for the divisor-diagonal part of a finite product trace. -/
theorem collision_square {ι κ : Type} [DecidableEq κ] (s : Finset ι)
    (f : ι → κ) (b : ι → ℝ) (D : ℕ)
    (cap : ∀ z ∈ s.image f, (s.filter fun i => f i = z).card ≤ D) :
    ∑ z ∈ s.image f, (∑ i ∈ s with f i = z, b i)^2 ≤
       D * ∑ i ∈ s, (b i)^2 := by
  rw [← sum_fiberwise_of_maps_to (s:=s) (t:=s.image f)
    (fun x hx => mem_image_of_mem f hx) (fun i => (b i)^2),mul_sum]
  apply sum_le_sum
  intro z hz
  have h := sum_mul_sq_le_sq_mul_sq (s.filter fun i => f i = z)
     (fun _ => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap z hz)
    (sum_nonneg fun i _ => sq_nonneg _))

theorem product_fibre (s : Finset (ℕ × ℕ)) {n : ℕ} (hn : n ≠ 0) :
    (s.filter fun p => p.1*p.2 = n).card ≤ n.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hn⟩
  · intro p hp q hq hh
    have pe := (mem_filter.mp hp).2
    have qe := (mem_filter.mp hq).2
    have h0 : p.1 ≠ 0 := by intro h; rw [h,zero_mul] at pe; exact hn pe.symm
    exact Prod.ext hh (mul_left_cancel₀ h0 (pe.trans (by rw [hh,qe])))
end MX18
