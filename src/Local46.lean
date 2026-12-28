import Equation46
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
inductive Local46 where
  | root (p : ℕ) (hp : p.Prime) (n : ℕ) (eps : ℂ)
  | num (p : ℕ) (hp : p.Prime) (α : ℂ)
  | den (p : ℕ) (hp : p.Prime) (β : ℂ) (h : ‖β‖ < p)

theorem scalePole46 {p : ℕ} (hp : p.Prime) {β : ℂ} (h : ‖β‖ < p) :
    ‖β/(p:ℂ)‖ < 1 := by
  have t := hp.pos
  rw [norm_div,Complex.norm_natCast,div_lt_one (by positivity)]
  exact h

def Local46.factor : Local46 → Bad46
  | .root p hp n eps =>
    .linear (p^n) 1 (pow_pos hp.pos _) one_pos 0 (eps * mon46 ((p:ℝ)^n) (1/2))
  | .num p hp α => .linear p 1 hp.pos one_pos 1 (-α)
  | .den p hp β h => .pole p hp (β/p) (scalePole46 hp h)

def Local46.atS (χ : Char45 q) (s : ℂ) : Local46 → ℂ
  | .root p _ n eps => eps * χ (p:ZMod q)^n * mon46 ((p:ℝ)^n) (1/2-s)
  | .num p _ α => 1 - α * χ (p:ZMod q) * mon46 p (-s)
  | .den p _ β _ => (1 - β * χ⁻¹ (p:ZMod q) * mon46 p (-(1-s)))⁻¹

theorem monSub46 (x : ℝ) (s t : ℂ) :
    mon46 x (s-t) = mon46 x s * mon46 x (-t) := by
  rw [mon46,mon46,mon46,← Complex.exp_add]
  congr 1;ring

theorem localEq46 [Fact q.Prime] (χ : Char45 q) (s : ℂ) (j : Local46) :
    j.atS χ s = j.factor.value χ s := by
  cases j with
  | root p hp n eps =>
    simp only [Local46.atS,Local46.factor,Bad46.value,Nat.cast_one,Nat.cast_pow,
      inv_one,mul_one,map_pow,div_one,zero_add]
    rw [monSub46]
    ring
  | num p hp α =>
    simp [Local46.atS,Local46.factor,Bad46.value,sub_eq_add_neg]
  | den p hp β h =>
    have v := hp.pos
    have e : mon46 p (-(1-s)) = (p:ℂ)⁻¹ * mon46 p s := by
      rw [show -(1-s) = -1 - -s by ring,monSub46,neg_neg,
          monCpow46 (by positivity),Complex.cpow_neg,Complex.cpow_one]
      push_cast
      rfl
    simp only [Local46.atS,Local46.factor,Bad46.value,e,MulChar.inv_apply']
    ring_nf

def product46 : List Local46 → Bad46
  | [] => .linear 1 1 one_pos one_pos 1 0
  | j::l => .mul j.factor (product46 l)

theorem productEq46 [Fact q.Prime] (χ : Char45 q) (s : ℂ) (l : List Local46) :
    (l.map (Local46.atS χ s)).prod = (product46 l).value χ s := by
  induction l with
  | nil => simp [product46,Bad46.value]
  | cons j l ih => simp only [List.map_cons,List.prod_cons,product46,Bad46.value,ih,localEq46]

end Spec
end Estimate
end MX19
