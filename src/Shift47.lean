import Euler47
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


def shiftRoots47 (c : ℂ) (Z : Nat.Primes → Fin m → ℂ) (p : Nat.Primes) (i : Fin m) :=
  Z p i * mon46 p.val c

def dualRoots47 (Z : Nat.Primes → Fin m → ℂ) (p : Nat.Primes) (i : Fin m) :=
  conj (Z p i)

theorem monAdd47 (x : ℝ) (s t : ℂ) :
    mon46 x s * mon46 x t = mon46 x (s+t) := by
  simp [mon46,add_mul,Complex.exp_add]

theorem primeShift47 (c : ℂ) (Z : Nat.Primes → Fin m → ℂ) (χ : Char45 q) (s : ℂ) :
    prime47 (shiftRoots47 c Z) χ (s+c) = prime47 Z χ s := by
  funext p
  have e : mon46 p.val c * mon46 p.val (-(s+c)) = mon46 p.val (-s) := by
    rw [monAdd47]; congr 1; ring
  unfold prime47 det47
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [shiftRoots47,← e]
  ring

theorem primeStar47 (Z : Nat.Primes → Fin m → ℂ) (χ : Char45 q) (s : ℂ) :
    prime47 (dualRoots47 Z) χ⁻¹ (conj s) = conj ∘ prime47 Z χ s := by
  funext p
  have t : conj (χ (p.val:ZMod q)) = χ⁻¹ (p.val:ZMod q) := by
    rw [← MulChar.star_eq_inv,MulChar.star_apply,Complex.star_def]
  simp only [Function.comp_apply,prime47,det47,dualRoots47,mon46,map_inv₀,map_prod,map_sub,
    map_one,map_mul,t,← Complex.exp_conj,map_neg,Complex.conj_ofReal]

theorem auxShift47 (c : ℂ) (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ)
    (χ : Char45 q) (s : ℂ) :
    tate46 (fun j => δ j * mon46 q c) ψ χ (s+c) = tate46 δ ψ χ s := by
  refine prod_congr rfl fun j _ => ?_
  rw [mul_assoc (δ j),monAdd47]
  rw [show c+(1/2-(s+c))=1/2-s by ring]

theorem origin47 (ha : Mult44 a) (u : absolute44 a) (E : Places47 a m)
    (c : ℂ) (χ : Char45 q) {s : ℂ} (h : 1 < s.re) :
    HasProd (prime47 (shiftRoots47 c (roots47 E)) χ (s+c)) (LSeries (coeff46 a χ) s) := by
  rw [primeShift47]
  exact product47 ha u E χ h

theorem dualOrigin47 (ha : Mult44 a) (u : absolute44 a) (E : Places47 a m)
    {c : ℂ} (hc : c.re = 0) (χ : Char45 q) {s : ℂ} (h : 1 < s.re) :
    HasProd (prime47 (dualRoots47 (shiftRoots47 c (roots47 E))) χ⁻¹ (s-c))
      (LSeries (coeff46 (fun n => star (a n)) χ⁻¹) s) := by
  have e : conj (conj s+c) = s-c := by
    apply Complex.ext <;> simp [hc,sub_eq_add_neg]
  have b := (origin47 ha u E c χ (s := conj s) (by simpa)).map (conj : ℂ →+* ℂ)
    Complex.continuous_conj
  rw [← primeStar47,e,standard46] at b
  have r := dualStar46 χ a (1-s)
  simp only [dual46,map_sub,map_one,sub_sub_cancel] at r
  rw [standard46,← r]
  exact b

end Spec
end Estimate
end MX19
