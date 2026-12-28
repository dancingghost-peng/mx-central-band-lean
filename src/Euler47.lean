import Power47
import Mathlib.NumberTheory.EulerProduct.Basic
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open scoped ComplexConjugate
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


abbrev Places47 (a : ℕ → ℂ) (m : ℕ) :=
  ∀ p : ℕ, [Fact p.Prime] → Euler45 a p m

def roots47 (E : Places47 a m) (p : Nat.Primes) : Fin m → ℂ :=
  @Euler45.z _ _ _ ⟨p.property⟩ (@E p ⟨p.property⟩)

def prime47 (Z : Nat.Primes → Fin m → ℂ) (χ : Char45 q) (s : ℂ) (p : Nat.Primes) :=
  (det47 (Z p) (χ (p.val:ZMod q) * mon46 p.val (-s)))⁻¹

theorem deleted47 (Z : Nat.Primes → Fin m → ℂ) (χ : Char45 q) (s : ℂ) :
    prime47 Z χ s ⟨q,Fact.out⟩ = 1 := by
  simp [prime47,det47,MulChar.map_zero]

theorem localSeries47 (ha : Mult44 a) (u : absolute44 a) (E : Places47 a m)
    (χ : Char45 q) {s : ℂ} (h : 1 < s.re) (p : Nat.Primes) :
    (∑' k : ℕ, Lterm46 a χ s (p.val^k)) = prime47 (roots47 E) χ s p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let t := χ (p.val:ZMod q) * mon46 p.val (-s)
  have e : (fun k => Lterm46 a χ s (p.val^k)) = fun k => a (p.val^k) * t^k := by
    funext k
    simp only [Lterm46,Nat.cast_pow,map_pow,monPow46,t,mul_pow]
    ring
  rw [e]
  apply powerEuler47 (E p.val) ha.one
  rw [← e]
  exact (Labs46 u χ h).of_norm.comp_injective (Nat.pow_right_injective p.property.two_le)

theorem multi47 (ha : Mult44 a) (χ : Char45 q) (s : ℂ) :
    Mult44 (Lterm46 a χ s) := by
  constructor
  · simp [Lterm46,ha.one,mon46]
  intro x y h
  by_cases r : x = 0
  · simp [r,Lterm46,MulChar.map_zero]
  by_cases t : y = 0
  · simp [t,Lterm46,MulChar.map_zero]
  simp only [Lterm46,Nat.cast_mul,map_mul,ha.mul h,
    monTimes46 (show (0:ℝ) < x by positivity) (show (0:ℝ) < y by positivity)]
  ring

theorem product47 (ha : Mult44 a) (u : absolute44 a) (E : Places47 a m)
    (χ : Char45 q) {s : ℂ} (h : 1 < s.re) :
    HasProd (prime47 (roots47 E) χ s) (LSeries (coeff46 a χ) s) := by
  rw [standard46]
  have f := multi47 ha χ s
  have e := EulerProduct.eulerProduct_hasProd f.one f.mul (Labs46 u χ h)
    (by simp [Lterm46,MulChar.map_zero])
  simpa only [localSeries47 ha u E χ h] using! e

end Spec
end Estimate
end MX19
