import Series41
import Optimize41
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
variable {T a b r s : ℝ} {z w : ℂ}
structure Lift41 (p : ℕ) (x : ℝ) where
  J : Finset (Fin 5)
  top : 0 ∈ J
  degree : 2 ≤ J.card
  a : ℕ → ℂ
  atZero : a 0 = 0
  atP : ∀ m, a (p^m) = (local41 J x m : ℂ)
  R : ℕ → Finset ℕ
  primes : ∀ᶠ d : ℕ in atTop, ∀ q ∈ R d,
    Nat.Prime q ∧ p^d ≤ q ∧ q < 2*p^d ∧ q ≠ p
  supply : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    c*(p:ℝ)^d ≤ (R d).card * Real.log ((p:ℝ)^d)
  g : ℝ → ℝ
  normed : g 1 = 1
  bounded : ∀ t, |g t| ≤ 1
  converges : ∀ σ : ℝ, 1 < σ → Summable fun b : ℕ => ‖a b‖ / (b:ℝ)^σ
  row : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ q ∈ R d, ‖row41 (p^d) q a (fun b => g ((b:ℝ)/((p:ℝ)^d)^8))‖ ≤
      C*(((p:ℝ)^d)^7 + ((p:ℝ)^d)^((7:ℝ)+ε))

theorem Lift41.relax {x : ℝ} (B : Lift41 p x) (hp : p.Prime) (t : (p:ℝ)^8 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ q ∈ B.R d, (p:ℝ)^d * ‖row41 (p^d) q B.a (fun b => B.g ((b:ℝ)/((p:ℝ)^d)^8))‖ ≤ C*T^d := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  obtain ⟨σ,s,b⟩ := margin41 (P:=(p:ℝ)) (e:=8) pos
    (by norm_num;exact t)
  obtain ⟨C,u,v⟩ := B.row (σ-8) (by linarith)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [v] with d hd
  intro q hq
  have a : ((p:ℝ)^d)*((p:ℝ)^d)^7 ≤ T^d := by
    rw [← pow_succ',← pow_mul, mul_comm d, pow_mul]
    exact pow_le_pow_left₀ (by positivity) t.le d
  have k : ((p:ℝ)^d)*((p:ℝ)^d)^((7:ℝ)+(σ-8)) ≤ T^d := by
    have l : ((p:ℝ)^d)^σ = ((p:ℝ)^σ)^d := by
      rw [← Real.rpow_natCast_mul pos.le,mul_comm,Real.rpow_mul_natCast pos.le]
    rw [show (7:ℝ)+(σ-8) = σ-1 by ring, Real.rpow_sub_one (by positivity),mul_div_cancel₀ _ (by positivity),l]
    exact pow_le_pow_left₀ (by positivity) b.le d
  refine (mul_le_mul_of_nonneg_left (hd q hq) (by positivity : 0 ≤ (p:ℝ)^d)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a k) u.le]

def Lift41.amplify {x : ℝ} (B : Lift41 p x) (hp : p.Prime) : BB41 p x where
  J := B.J
  top := B.top
  degree := B.degree
  a := B.a
  atZero := B.atZero
  atP := B.atP
  R := B.R
  primes := B.primes
  supply := B.supply
  g := B.g
  normed := B.normed
  bounded := B.bounded
  absSum _ := series41 hp B.atZero B.converges
  dual _ := B.relax hp
end Spec
end Estimate
end MX19
