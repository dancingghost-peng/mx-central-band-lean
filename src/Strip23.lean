import Surface23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

/-- A smooth, signed nonzero block, with r an integer of either sign.
j = j₁, v = j₂/gcd(j₁,j₂); P = j*v. -/
structure Strip23 where
  r : ℤ
  j : ℕ
  v : ℕ
  ι : ℤ
  a : ℤ
  X : ℕ
  sgn : ℤ
  D : Finset ℕ
  S : Finset ℕ
  K : Finset ℕ
  Y : ℝ
  φ : Test
  V : Test
  src : Source23
  hr : r ≠ 0
  hj : 0 < j
  hv : 0 < v
  hι : (v:ℤ) ∣ r*ι-1
  ha : r ∣ (v:ℤ)*a-1
  hl : ∀ l ∈ S, 0 < l
  hk : ∀ k ∈ K, 0 < k
  unity : ∀ l ∈ S, ∀ k ∈ K, src.bump (pt (Real.log (k*(j*v):ℕ)) (Real.log l)) = 1
  out : ∀ k ∉ K, 0 < k → φ.f (Real.log (k*(j*v):ℕ)) = 0

namespace Strip23
variable (b : Strip23)
def P := b.j*b.v
def A := axisWeight b.V.dual b.Y b.r.natAbs (-residueNum b.r b.a)
def F := b.src.sheets b.r b.v
def test (d k : ℕ) := b.src.p d (Real.log (k*b.P:ℕ))
def raw (d l k : ℕ) :=
  b.φ.f (Real.log (k*b.P:ℕ)) * b.V.read (l/b.Y) *
    dual23 (b.test d k) (k*b.j) b.v b.ι (b.sgn*(b.X*d:ℕ)) l
def block := ∑ d ∈ b.D, ∑ l ∈ b.S, ∑ k ∈ b.K, if k.Coprime b.r.natAbs then b.raw d l k else 0

theorem axis (l : ℕ) :
    star (b.A l) = (𝐞 ((residueNum b.r b.a:ℝ)/b.r.natAbs*l):ℂ)*b.V.read (l/b.Y) := by
  simp only [A,axisWeight,Test.sample,Test.dual_read,Int.cast_neg,neg_div,neg_mul,opposite,
    star_mul,star_star]
  ring

def integrand (d l k : ℕ) (y : ℝ) :=
  if k.Coprime b.r.natAbs then
    star (b.A l) * (klSigned b.sgn (b.X*d) l (k*b.P) / ((k*b.P:ℕ):ℂ)) *
      b.φ.f (Real.log (k*b.P:ℕ)) *
      b.F y d (pt (Real.log (k*b.P:ℕ)) (Real.log l)) else 0

theorem integrate (d : ℕ) {l k : ℕ} (hl : l ∈ b.S) (hk : k ∈ b.K) :
    Integrable (b.integrand d l k) ∧
    (∫ y : ℝ, b.integrand d l k y) = if k.Coprime b.r.natAbs then b.raw d l k else 0 := by
  have hc : 0 < k*b.P := Nat.mul_pos (b.hk k hk) (Nat.mul_pos b.hj b.hv)
  have he := b.src.fibre_integral b.r b.v d hc (b.hl l hl) (b.unity l hl k hk)
  unfold integrand
  by_cases ht : k.Coprime b.r.natAbs
  · simp only [if_pos ht]
    refine ⟨he.1.const_mul _,?_⟩
    rw [integral_const_mul,raw,unfold_dual _ _ _ _ b.hr b.hv b.hι b.ha,b.axis]
    unfold F test
    rw [he.2,Nat.mul_assoc k b.j b.v]
    unfold P
    ring
  · simp [ht]

theorem integral_eq :
    b.block = ∫ y : ℝ, primal23 b.r.natAbs b.P b.X b.sgn b.D b.S b.K (b.F y) b.A b.φ := by
  have hi (d l : ℕ) (hl : l ∈ b.S) := integrable_finsetSum b.K
    (fun k hk => (b.integrate d hl hk).1)
  change _ = ∫ y : ℝ, ∑ d ∈ b.D, ∑ l ∈ b.S, ∑ k ∈ b.K, b.integrand d l k y
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum b.S (hi d))]
  apply sum_congr rfl
  intro d _
  rw [integral_finsetSum _ (hi d)]
  apply sum_congr rfl
  intro l hl
  rw [integral_finsetSum _ (fun k hk => (b.integrate d hl hk).1)]
  exact sum_congr rfl fun k hk => (b.integrate d hl hk).2.symm
end Strip23
end MX19
