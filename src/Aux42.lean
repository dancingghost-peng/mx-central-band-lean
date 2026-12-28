import Units42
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
/-- Ordinary moduli only, with the standard nonnegative representative. -/
def Weil42 : Prop := ∀ x y c : ℕ, 0 < x → 0 < y → 0 < c →
  ‖klSigned 1 x y c‖ ≤ c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd (x.gcd y) : ℝ)

theorem weil_transfer42 (w : Weil42) : Weil31 := by
  intro x y c hx hy hc
  rw [ordinary42 hc]
  exact w x y c hx hy hc

def LogZeta42 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 →
  1 ≤ C * Real.log (2+|t|) * ‖riemannZeta (1+Complex.I*t)‖

theorem zeta_transfer42 (b : LogZeta42) : ∃ Z : ℝ, lower113 Z := by
  obtain ⟨C,hc,h⟩ := b
  refine ⟨C*4,by positivity,?_⟩
  intro t ht
  have a := h (2*t) (by positivity)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Complex.ofReal_mul,Complex.ofReal_ofNat,
    show Complex.I * (2*(t:ℂ)) = 2*Complex.I*t by ring] at a
  have k := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1+|t|))
  rw [Real.log_sqrt (by positivity)] at k
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have l : Real.log (2+2*|t|) ≤ 4*Real.sqrt (1+|t|) := by
    rw [show 2 + 2*|t| = 2*(1+|t|) by ring,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.sqrt_nonneg (1+|t|)]
  rw [mul_assoc C 4]
  exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l hc) (norm_nonneg _))

def positiveJ42 (h : ℂ → ℂ) (z : ℝ) :=
  ∫ u : ℝ, waveKernel 1 (u:ℂ) z * mu31 h u

theorem positiveJ_eq42 (h : ℂ → ℂ) : positiveJ42 h = bessel31 h := by
  funext z
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases e : u = 0
  · subst u
    simp [mu31]
  simp only [waveKernel,if_true,agree_real z u e]
end Spec
end Estimate
end MX19
