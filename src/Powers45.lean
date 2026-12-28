import Hyper45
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

variable {X Q δ : ℝ}
theorem soft45 (hm : 1 ≤ m) (hq : 1 ≤ Q) (hx : 1 ≤ X) (hd : 0 < δ) :
    Q^exponent45 m * (Q^m/X)^(δ/(m:ℝ)) ≤ Q^(exponent45 m+δ) := by
  have a : (0:ℝ) < m := by exact_mod_cast hm
  have b : 0 < Q := by linarith
  rw [Real.rpow_add b]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have l : Q^m / X ≤ Q^m := div_le_self (by positivity) hx
  refine (Real.rpow_le_rpow (by positivity) l (by positivity : 0 ≤ δ/(m:ℝ))).trans ?_
  rw [← Real.rpow_natCast_mul b.le, mul_div_cancel₀ _ a.ne']

theorem far45 (hm : 1 ≤ m) (hq : 1 ≤ Q) (hx : 1 ≤ X)
    (hf : Q^(2*m+1) ≤ X^2) :
    Q^exponent45 m * (Q^m/X)^((↑(4*m+1:ℕ)):ℝ) ≤ 1 / X := by
  have x : 0 < X := by linarith
  have u : 0 < Q := by linarith
  have w : Q^exponent45 m ≤ Q^m := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq (expRange45 hm).2
  rw [Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (Q^m / X)^(4*m+1))).trans ?_
  rw [div_pow,← mul_div_assoc,← pow_mul,← pow_add]
  have r : Q^(m+m*(4*m+1)) ≤ X^(4*m) := by
    have t := pow_le_pow_left₀ (by positivity) hf (2*m)
    rwa [← pow_mul,← pow_mul,show (2*m+1)*(2*m)=m+m*(4*m+1) by ring,
      show 2*(2*m)=4*m by ring] at t
  rw [pow_succ X (4*m),div_le_div_iff₀ (by positivity) x,one_mul]
  exact mul_le_mul_of_nonneg_right r x.le

end Spec
end Estimate
end MX19
