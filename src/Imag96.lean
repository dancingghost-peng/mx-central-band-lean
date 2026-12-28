import Decay96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

open scoped ComplexConjugate
theorem gamma_it {t : ℝ} (p : 1 ≤ 2*t) :
    ‖(Complex.Gamma (1+orderP t))⁻¹‖ * Real.sqrt (2*t) ≤ 2*Real.sinh (π*t) := by
  let z := orderP t
  have pt : 0<t := by linarith
  have a : 1 ≤ π*t := by nlinarith [Real.pi_gt_three]
  have b : 1 ≤ Real.sinh (π*t) := a.trans (Real.self_le_sinh_iff.mpr (by linarith))
  have r := Complex.Gamma_mul_Gamma_one_sub z
  have c : 1-z = conj (1+z) := by
    have e : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    simp [z,orderP,e];ring
  have sn : Complex.sin (π*z) = (↑(Real.sinh (2*(π*t))):ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ↑(2*(π*t):ℝ)*Complex.I by unfold z orderP;push_cast;ring,
        Complex.sin_mul_I,Complex.ofReal_sinh]
  have e : ‖z‖ = 2*t := by
    simp [z,orderP,abs_of_pos pt]
  have w : z ≠ 0 := norm_pos_iff.mp (by rw [e];positivity)
  have hs : 0 < Real.sinh (2*(π*t)) := Real.sinh_pos_iff.mpr (by positivity)
  rw [c,Complex.Gamma_conj,sn] at r
  have v := congrArg (fun q : ℂ => ‖q‖) r
  simp only [norm_mul,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_pos hs,Complex.norm_I,mul_one] at v
  let G := ‖Complex.Gamma (1+z)‖
  have h : G^2 = 2*t*(π/Real.sinh (2*(π*t))) := by
    rw [sq]
    rw [← v,← e]
    have j : G = ‖z‖ * ‖Complex.Gamma z‖ := by
      unfold G;rw [add_comm,Complex.Gamma_add_one z w,norm_mul]
    rw [← mul_assoc,← j]
  have g : 0 < G := by
    have m : 0 < G^2 := by rw [h];positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro d;rw [← d] at m;norm_num at m)
  rw [norm_inv]
  change G⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ g]
  apply le_of_sq_le_sq _ (mul_nonneg g.le (by linarith))
  rw [Real.sq_sqrt (by linarith),mul_pow,h]
  have y : Real.cosh (π*t) ≤ 2*Real.sinh (π*t) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (π*t)]
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hs,Real.sinh_two_mul]
  rw [mul_assoc (2*t) π]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : 0 < Real.sinh (π*t) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left y hh.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (Real.sinh (π*t)))]
end MX96
