import Filter45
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

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

variable [hp : Fact q.Prime]
def kl45 (m : ℕ) (ψ : AddChar (ZMod q) ℂ) (z : ZMod q) :=
  ∑ x : Fin m → ZMod q, if z = ∏ i, x i then ∏ i, ψ (x i) else 0

def Deligne45 (m : ℕ) (ψ : AddChar (ZMod q) ℂ) :=
  ∀ z : ZMod q, z ≠ 0 → ‖kl45 m ψ z‖ ≤ m * (q:ℝ)^(((m:ℝ)-1)/2)

theorem gaussPower45 (χ : Char45 q) (ψ : AddChar (ZMod q) ℂ) (m : ℕ) :
    gaussSum χ ψ ^ m =
      ∑ x : Fin m → ZMod q, χ (∏ i, x i) * (∏ i, ψ (x i)) := by
  have e := Fintype.prod_sum (fun (_ : Fin m) (a : ZMod q) => χ a * ψ a)
  simpa only [gaussSum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,map_prod] using e

theorem gaussAll45 {A y : ZMod q} (h : A ≠ 0) (v : y ≠ 0)
    (m : ℕ) (ψ : AddChar (ZMod q) ℂ) :
    ∑ χ : Char45 q, factor45 A χ * (χ y * gaussSum χ ψ ^ m) =
      (q.totient:ℂ) * (kl45 m ψ (A/y) + kl45 m ψ (-A/y)) := by
  simp_rw [gaussPower45,Finset.mul_sum]
  rw [Finset.sum_comm,kl45,kl45,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have u (χ : Char45 q) : factor45 A χ * (χ y * (χ (∏ i, x i) * (∏ i, ψ (x i)))) =
      factor45 A χ * χ (y * ∏ i, x i) * (∏ i, ψ (x i)) := by rw [map_mul];ring
  simp_rw [u]
  rw [← Finset.sum_mul,collapse45 h]
  have lemmaEq (t : ZMod q) : t = y*(∏ i, x i) ↔ t/y = ∏ i, x i := by
    rw [div_eq_iff v,mul_comm]
  simp only [lemmaEq]
  split <;> split <;> simp [add_mul,mul_add]

def hyper45 (m : ℕ) (ψ : AddChar (ZMod q) ℂ) (A y : ZMod q) : ℂ :=
  ∑ χ ∈ twists45 q, factor45 A χ * (χ y * gaussSum χ ψ ^ m)

theorem gaussErase45 {A y : ZMod q} (h : A ≠ 0) (v : y ≠ 0) (m : ℕ)
    {ψ : AddChar (ZMod q) ℂ} (ne : ψ ≠ 1) :
    hyper45 m ψ A y = (q.totient:ℂ)*(kl45 m ψ (A/y)+kl45 m ψ (-A/y)) - 2*(-1)^m := by
  unfold hyper45 twists45
  rw [sum_erase_eq_sub (Finset.mem_univ 1),gaussAll45 h v,factorOne45 h,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr v),gaussSum_one_left ne,one_mul]

end Spec
end Estimate
end MX19
