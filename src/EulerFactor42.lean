import End41
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
def volume42 (N : ℕ) : ℝ := ∏ p ∈ N.primeFactors, (1 + 1/(p:ℝ))

def tildeSq42 (N M : ℕ) : ℝ := ∏ p ∈ N.primeFactors,
  if p ∣ Nat.gcd M (N/M) then ((p:ℝ)-1)/(p+1) else (p:ℝ)/(p+1)

theorem volPos42 (N : ℕ) : 0 < volume42 N := by
  exact prod_pos fun p _ => by positivity

theorem volCancel42 (sf : Squarefree N) (M : DivAt N) :
    volume42 N * tildeSq42 N M = 1 := by
  have e := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors M.property)
  have cp : Nat.Coprime M.val (N/M.val) := Nat.coprime_of_squarefree_mul (by rw [e];exact sf)
  rw [volume42,tildeSq42,← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have h0 := h.pos
  rw [cp.gcd_eq_one,if_neg h.not_dvd_one]
  field_simp

theorem denom42 (sf : Squarefree N) (M : DivAt N) :
    Real.sqrt (N * volume42 N) * Real.sqrt (tildeSq42 N M) = Real.sqrt N := by
  have v := volPos42 N
  rw [← Real.sqrt_mul (by positivity),mul_assoc,volCancel42 sf M,mul_one]

def partialL42 (N : ℕ) (t : ℝ) : ℂ :=
  riemannZeta (1+2*Complex.I*t) * ∏ p ∈ N.primeFactors, (1 - twist (-2*t) p / (p:ℂ))

def invL42 (N : ℕ) (t : ℝ) : ℂ := if t = 0 then 0 else (partialL42 N t)⁻¹

theorem euler42 (N : ℕ) (t : ℝ) :
    invL42 N t =
      (if t=0 then 0 else (riemannZeta (1+2*Complex.I*t))⁻¹) * euler N (twist (-2*t)) := by
  unfold invL42 partialL42 euler
  split
  · rw [zero_mul]
  rw [mul_inv,prod_inv_distrib]

def divisor42 (N M x : ℕ) (t : ℝ) :=
  ∑ d ∈ M.divisors, if d ∣ x then
    (d:ℂ) * (ArithmeticFunction.moebius (M/d):ℂ) *
      ∑ c ∈ (x/d).divisors, if c.Coprime (N/M) then twist (-2*t) c else 0 else 0

theorem expand42 (N M x : ℕ) (t : ℝ) : divisor42 N M x t =
    ∑ d ∈ M.divisors, if d ∣ x then
       (d:ℂ) * ∑ c ∈ (x/d).divisors, inner N M t d c else 0 := by
  refine sum_congr rfl fun d _ => ?_
  split
  · rw [mul_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    simp [inner,mul_ite]
  rfl
end Spec
end Estimate
end MX19
