import Columns42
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
/-- y=t/n after the common positive-mode projection. The W-K conversion
is W_{0,iu}(4πt) = 2√t K_{iu}(2πt) in the classical citation. -/
theorem maass_scale42 (k : ℕ) (ν t : ℝ) :
    shape31 false k ν t = (Real.sqrt t:ℂ)*besselK (Complex.I*order ν) (2*π*t) := by
  rw [shape31,if_neg (by decide : false ≠ true),KK,show 4*π*(t/2) = 2*π*t by ring]

theorem hol_power42 (t : ℝ) (ht : 0 < t) (k : ℕ) :
    (4*π)^(((k:ℝ)-1)/2) * t^((k:ℝ)/2) =
      (4*π*t)^((k:ℝ)/2)/Real.sqrt (4*π) := by
  rw [show ((k:ℝ)-1)/2 = (k:ℝ)/2-1/2 by ring,Real.rpow_sub (by positivity),
    Real.sqrt_eq_rpow,Real.mul_rpow (by positivity) ht.le]
  ring

theorem bk_hol42 (k n : ℕ) (v t : ℝ) (hn : 0 < n) (ht : 0 < t) (hk : 0 < k) :
    (normBK42 true k v : ℂ) * shape31 true k v t =
      (↑(Real.sqrt n * (π*Real.sqrt 2/Real.sqrt (Real.Gamma k)) *
       (4*π*t)^((k:ℝ)/2) * Real.exp (-(2*π*t)) / Real.sqrt (4*π*n) : ℝ):ℂ) := by
  have g : 0 < Real.Gamma k := Real.Gamma_pos_of_pos (by positivity)
  have e : normBK42 true k v = π*Real.sqrt 2/Real.sqrt (Real.Gamma k) := by
    rw [normBK42,if_pos rfl,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le,mul_comm]
  rw [shape31,if_pos rfl,e,hol_power42 t ht,Real.sqrt_mul (by positivity : 0 ≤ 4*π),
    ← Complex.ofReal_mul]
  congr 1
  field_simp

theorem dr_hol42 (k n : ℕ) (v t : ℝ) (ht : 0 < t) :
    (normDr42 true n:ℂ) * shape31 true k v t =
      (↑(Real.sqrt n * (4*π*t)^((k:ℝ)/2) * Real.exp (-(2*π*t)) : ℝ):ℂ) := by
  rw [normDr42,if_pos rfl,shape31,if_pos rfl,hol_power42 t ht,← Complex.ofReal_mul]
  congr 1
  have d := (Real.sqrt_pos.mpr (by positivity : 0 < 4*π)).ne'
  field_simp
end Spec
end Estimate
end MX19
