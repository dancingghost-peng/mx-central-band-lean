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
open scoped ComplexConjugate

theorem dualStar46 (χ : Char45 q) (a : ℕ → ℂ) (s : ℂ) :
    conj (series46 a χ (1-conj s)) = dual46 a χ s := by
  rw [dual46,series46,series46,Complex.conj_tsum]
  apply tsum_congr
  intro b
  have t : conj (χ (b:ZMod q)) = χ⁻¹ (b:ZMod q) := by
    rw [← MulChar.star_eq_inv,MulChar.star_apply,Complex.star_def]
  simp only [Lterm46,map_mul,t,Complex.star_def,mon46,← Complex.exp_conj,
    map_neg,map_sub,map_one,starRingEnd_self_apply,Complex.conj_ofReal]

def tate46 [Fact q.Prime] (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) (s : ℂ) :=
  ∏ i, δ i * mon46 q (1/2-s) * (gaussSum χ ψ / (Real.sqrt q:ℂ))

theorem tateEq46 [hp : Fact q.Prime] (δ : Fin m → ℂ) (ψ : AddChar (ZMod q) ℂ)
    (χ : Char45 q) (s : ℂ) : tate46 δ ψ χ s = atQ46 δ ψ χ s := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp.out.pos
  have z : (Real.sqrt q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have h : mon46 q (1/2) = (Real.sqrt q:ℂ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hq,Complex.ofReal_exp,mon46]
    push_cast
    ring_nf
  refine Finset.prod_congr rfl fun i _ => ?_
  change δ i * mon46 q (1/2-s) * (gaussSum χ ψ / (Real.sqrt q:ℂ)) =
    δ i * mon46 q (-s) * gaussSum χ ψ
  rw [show mon46 q (1/2-s) = mon46 q (1/2) * mon46 q (-s) by
        simp only [mon46,← Complex.exp_add];congr 1;ring, h]
  field_simp

end Spec
end Estimate
end MX19
