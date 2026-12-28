import Atlas26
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
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

def factor (hol : Bool) : ℂ :=
  ((Real.sqrt (if hol then 2/π else 2):ℝ):ℂ)
theorem factor_le (hol : Bool) : ‖factor hol‖^2 ≤ 2 := by
  rw [factor,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have := Real.two_le_pi
  cases hol
  · simp
  · simp only [if_true]
    rw [Real.sq_sqrt (by positivity),div_le_iff₀ Real.pi_pos]
    linarith

def drWeight (hol : Bool) (k : ℕ) (ν : ℝ) : ℝ :=
  if hol then Real.Gamma k else
    if ν < 0 then (Real.cos (π*Real.sqrt (-ν)))⁻¹ else (Real.cosh (π*Real.sqrt ν))⁻¹
structure Basis (q j : ℕ) (hol : Bool) (K ε : ℝ) where
  f : Forms q
  first : ∀ i ∈ f.I, f.eig i 1 = 1
  k : ℕ → ℕ
  ν : ℕ → ℝ
  I : Finset ℕ
  inc : f.I ⊆ I
  params : ∀ i ∈ I, if hol then 2 ≤ k i ∧ Even (k i) ∧ (k i:ℝ) ≤ 4*2^j
    else -(7/64)^2 ≤ ν i ∧ ν i ≤ (4*(2:ℝ)^j)^2
  r : ℕ → ℕ → ℂ
  changeOfBasis : ∀ i ∈ f.I, ∀ n : ℕ, 0 < n →
    f.a i * (f.eig i n:ℂ) = factor hol *
      ((Real.sqrt (drWeight hol (k i) (ν i)):ℂ) * ((Real.sqrt n:ℂ)*r i n))
  bound : ∀ i ∈ f.I, ∀ n : ℕ, 0 < n → |f.eig i n| ≤ price K ε n * amp n hol
  positive : ∀ i ∈ I, 0 ≤ drWeight hol (k i) (ν i)
  prop47 : ∀ (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ), 1/2 ≤ N →
    (∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) →
    ∑ i ∈ I, drWeight hol (k i) (ν i) *
      ‖∑ n ∈ s, v n * (Real.sqrt n:ℂ) * r i n‖^2 ≤
      K*((4*(2:ℝ)^j)^2 + N^(1+allowance ε)/q)*∑ n ∈ s, ‖v n‖^2

variable {hol : Bool}
def Basis.sieve (d : Basis q j hol K ε) (hk : 0 ≤ K) (he : 0 < ε) :
    Drappeau d.f (2^j) K (allowance ε) where
  basis := d.I
  D i n := (Real.sqrt (drWeight hol (d.k i) (d.ν i)):ℂ) * ((Real.sqrt n:ℂ)*d.r i n)
  sub := d.inc
  scale _ := factor hol
  norm _ _ := factor_le _
  coeff := d.changeOfBasis
  ht := one_le_pow₀ (by norm_num)
  hk := hk
  he := by unfold allowance;positivity
  prop47 s v N hn hs := by
    apply le_trans _ (d.prop47 s v N hn hs)
    apply sum_le_sum
    intro i hi
    rw [show (∑ n ∈ s, v n * ((Real.sqrt (drWeight hol (d.k i) (d.ν i)):ℂ) *
        ((Real.sqrt n:ℂ)*d.r i n))) =
        (Real.sqrt (drWeight hol (d.k i) (d.ν i)):ℂ) *
         ∑ n ∈ s, v n * (Real.sqrt n:ℂ) * d.r i n by
           rw [mul_sum]; apply sum_congr rfl; intro n _; ring,
      norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (d.positive i hi)]

end Spec

end Estimate
end MX19
