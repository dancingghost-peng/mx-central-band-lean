import Pet32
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
/-- The unnormalized hyperbolic measure on a chosen fundamental domain. -/
def hyp32 (Ω : Set Domain32) : Measure Domain32 :=
  (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (1 / z.2^2))

def degree32 (R : ℕ) : ℝ := ∏ p ∈ R.primeFactors, ((p:ℝ)+1)
theorem index_product32 {R : ℕ} (sf : Squarefree R) : index32 R = degree32 R := by
  rw [index32,vol,degree32]
  conv_lhs => lhs;rw [← Nat.prod_primeFactors_of_squarefree sf,Nat.cast_prod]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).pos
  field_simp

theorem volume32 {q R : ℕ} (sf : Squarefree (q*R)) :
    index32 (q*R)/index32 q = degree32 R := by
  have cp := Nat.coprime_of_squarefree_mul sf
  have hs := sf.squarefree_of_dvd (dvd_mul_right q R)
  have := Nat.pos_of_ne_zero hs.ne_zero
  have hv := vol_one q
  have nz : degree32 q ≠ 0 := by rw [← index_product32 hs,index32];positivity
  rw [index_product32 sf,index_product32 hs,degree32,cp.primeFactors_mul,prod_union cp.disjoint_primeFactors]
  exact mul_div_cancel_left₀ _ nz

/-- BM (5.9) in squarefree level, before orthogonalization. Only primes
appearing in exactly one of the two dilations contribute. -/
def local32 (E : ℕ → ℝ) (R d e : ℕ) : ℝ :=
  ∏ p ∈ R.primeFactors with bit32 d p ≠ bit32 e p,
    E p / (Real.sqrt p * (1 + 1/(p:ℝ)))

theorem local_eq32 (E : ℕ → ℝ) (R d e : ℕ) :
    local32 E R d e = gram32 (corr31 E) R d e := by
  rw [local32,prod_filter,gram32]
  apply prod_congr rfl
  intro p hp
  by_cases h : bit32 d p = bit32 e p
  · simp [h]
  rw [if_pos h,if_neg h,corr31,overlap31]
  have := (Nat.prime_of_mem_primeFactors hp).pos
  field_simp
  nlinarith [congrArg (fun x => x * E p * (p+1:ℝ)) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p))]

def Same32 (μ : Measure Domain32) (R : ℕ) (F : Field31) (E : ℕ → ℝ) : Prop :=
  ∀ d ∈ R.divisors, ∀ e ∈ R.divisors,
    Integrable (integrand32 (dilate31 d F) (dilate31 e F)) μ ∧
    pet32 μ (dilate31 d F) (dilate31 e F) =
      pet32 μ F F * (local32 E R d e:ℂ)

theorem raw32 {μ ν : Measure Domain32} {q R : ℕ} {E : ℕ → ℝ} {F : Field31}
    (sf : Squarefree (q*R)) (unit : pet32 ν F F = 1)
    (change : pet32 μ F F = degree32 R * pet32 ν F F)
    (h : Same32 μ R F E) : Raw32 μ q R E F where
  int d hd e he := (h d hd e he).1
  entry d hd e he := by
    rw [(h d hd e he).2,change,unit,mul_one,volume32 sf,local_eq32,Complex.ofReal_mul]
end Spec

end Estimate
end MX19
