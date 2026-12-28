import Gauss45
import Mathlib.NumberTheory.DirichletCharacter.Bounds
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

def exponent45 (m : ℕ) := ((m:ℝ)-1)/2
def cost45 (m : ℕ) := 2*(m:ℝ)+2

theorem expRange45 (hm : 1 ≤ m) : 0 ≤ exponent45 m ∧ exponent45 m ≤ m := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold exponent45
  constructor <;> linarith

theorem costPos45 (m : ℕ) : 0 < cost45 m := by unfold cost45; positivity

variable [hp : Fact q.Prime]
theorem hyperBound45 {ψ : AddChar (ZMod q) ℂ} (ne : ψ ≠ 1) (hm : 1 ≤ m)
    (D : Deligne45 m ψ) {A : ZMod q} (ha : A ≠ 0) (y : ZMod q) :
    ‖hyper45 m ψ A y‖ ≤ q.totient * (cost45 m * (q:ℝ)^exponent45 m) := by
  have h := costPos45 m
  by_cases z : y = 0
  · rw [z]
    have f : hyper45 m ψ A 0 = 0 := by simp [hyper45,MulChar.map_zero]
    rw [f,norm_zero];positivity
  rw [gaussErase45 ha z m ne]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    mul_one,Complex.norm_ofNat]
  have t := (norm_add_le _ _).trans
    (add_le_add (D _ (div_ne_zero ha z)) (D _ (div_ne_zero (neg_ne_zero.mpr ha) z)))
  have b : 1 ≤ (q.totient:ℝ) := by
    rw [(tot45 q).2.1]
    have : (2:ℝ) ≤ q := by exact_mod_cast hp.out.two_le
    linarith
  have w : 1 ≤ (q.totient:ℝ)*(q:ℝ)^exponent45 m :=
    one_le_mul_of_one_le_of_one_le b
      (Real.one_le_rpow (by exact_mod_cast hp.out.one_le) (expRange45 hm).1)
  unfold cost45
  unfold exponent45 at *
  linarith only [mul_le_mul_of_nonneg_left t (tot45 q).1.le,w]

end Spec
end Estimate
end MX19
