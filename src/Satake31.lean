import Frame31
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


namespace Spec
open Set

open scoped Topology
def theta31 (h : Bool) := if h then (0:ℝ) else 7/64
def coeff31 (x y : ℂ) (r : ℕ) := ∑ k ∈ range (r+1), x^k*y^(r-k)

theorem local_bound31 {x y : ℂ} {A : ℝ} (ha : 0 ≤ A) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (r : ℕ) : ‖coeff31 x y r‖ ≤ ((r:ℝ)+1)*A^r := by
  rw [coeff31]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range (r+1), A^r := by
      refine sum_le_sum (fun k hk => ?_)
      have he : k+(r-k) = r := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
      rw [norm_mul,norm_pow,norm_pow]
      apply le_trans (b:=A^k*A^(r-k)) (by gcongr)
      rw [← pow_add,he]
    _ = _ := by simp

structure Euler31 (q : ℕ) (h : Bool) (L : ℕ → ℝ) where
  x : ℕ → ℂ
  y : ℕ → ℂ
  bound : ∀ p : ℕ, p.Prime → ‖x p‖ ≤ (p:ℝ)^(theta31 h) ∧ ‖y p‖ ≤ (p:ℝ)^(theta31 h)
  good : ∀ p : ℕ, p.Prime → ¬ p ∣ q → x p*y p = 1 ∧ x p+y p = L p
  product : ∀ n : ℕ, 0 < n → (L n:ℂ) = ∏ p ∈ n.primeFactors, coeff31 (x p) (y p) (n.factorization p)

namespace Euler31
variable {q : ℕ} {h : Bool} {L : ℕ → ℝ} (a : Euler31 q h L)
include a
theorem good_prime31 (p : ℕ) (hp : p.Prime) (he : ¬ p ∣ q) : unram31 p (L p) := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h2 : (p:ℝ)^(theta31 h) ≤ (p:ℝ)^(7/64:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by unfold theta31;split <;> norm_num)
  exact ⟨a.x p,a.y p,(a.good p hp he).1,(a.good p hp he).2,
    (a.bound p hp).1.trans h2,(a.bound p hp).2.trans h2⟩

theorem global_bound31 (n : ℕ) (hn : 0 < n) :
    |L n| ≤ n.divisors.card * amp n h := by
  have hf : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = (n:ℝ) := by
    have h₁ := Nat.prod_primeFactors_coe_pow_factorization hn.ne'
    rw [← Finset.prod_attach n.primeFactors (fun p => (p:ℝ)^n.factorization p)]
    exact_mod_cast h₁.symm
  rw [← Real.norm_eq_abs,← Complex.norm_real,a.product n hn,norm_prod]
  apply le_trans (b:=∏ p ∈ n.primeFactors,
    ((n.factorization p:ℝ)+1)*((p:ℝ)^(n.factorization p))^(theta31 h))
  · apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have h₁ := a.bound p (Nat.prime_of_mem_primeFactors hp)
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm (↑(n.factorization p):ℝ),
        Real.rpow_mul_natCast (by positivity)]
    exact local_bound31 (by positivity) h₁.1 h₁.2 _
  rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (by intros;positivity),hf,
      Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  cases h <;> simp [amp,theta31,ram]

theorem lambda_one31 : L 1 = 1 := by
  have t := a.product 1 one_pos
  simpa using t
end Euler31

/-- Recover a coefficient using a height where the common radial function does
not vanish. The field representation below proves independence of that height. -/
def extract31 (h : Bool) (k : ℕ) (e : ℝ) (F : Field31) (n : ℕ) : ℂ :=
  if a : ∃ t : ℝ, 0 < t ∧ shape31 h k e t ≠ 0 then
    scaled31 F n a.choose / shape31 h k e a.choose
  else 0

theorem extract31_spec {h : Bool} {k n : ℕ} {e : ℝ} {F : Field31} {c : ℂ}
    (ha : if h then 2 ≤ k ∧ Even k else -(7/64)^2 ≤ e)
    (H : ∀ t : ℝ, 0 < t → scaled31 F n t = c * shape31 h k e t) :
    extract31 h k e F n = c := by
  have ex := shape31_some ha
  rw [extract31,dif_pos ex,H _ ex.choose_spec.1,mul_div_cancel_right₀ _ ex.choose_spec.2]

structure Surface31 (q : ℕ) (h : Bool) where
  live : ℕ → Prop
  fresh : ℕ → Prop
  k : ℕ → ℕ
  ν : ℕ → ℝ
  F : ℕ → Field31
  L : ℕ → ℕ → ℝ
  odd : ℕ → Bool
  admissible : ∀ i, live i →
    if h then 2 ≤ k i ∧ Even (k i) else -(7/64)^2 ≤ ν i
  finite : ∀ U : ℝ, {i | live i ∧
    (if h then (k i:ℝ) ≤ U else ν i ≤ U^2)}.Finite
  periodic : ∀ i, live i → ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F i x y) 1
  cont : ∀ i, live i → ∀ y : ℝ, 0 < y → Continuous (fun x => F i x y)
  separation : ∀ i, live i → ∀ n : ℕ, 0 < n →
    ∃ c : ℂ, ∀ t : ℝ, 0 < t → scaled31 (F i) n t = c * shape31 h (k i) (ν i) t
  eigen : ∀ i, live i → fresh i → ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
    scaled31 (F i) n t = scaled31 (F i) 1 t * (L i n:ℂ)
  euler : ∀ i, live i → fresh i → Euler31 q h (L i)
  law : ∀ i, live i → fresh i → hecke31 q (L i)
end Spec

end Estimate
end MX19
