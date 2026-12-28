import Affine38
import Cover38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

theorem noMode38 {v : ℝ → ℂ} {T : ℝ} (c : Continuous v)
    (p : Function.Periodic v T) (u : primitiveBound38 v) (a : ℝ) :
    (∫ x in a..a+T, v x) = 0 := by
  obtain ⟨C,b⟩ := u
  by_contra ne
  let m := ∫ x in a..a+T, v x
  have e : 0 < ‖m‖ := norm_pos_iff.mpr ne
  obtain ⟨l,h⟩ := exists_nat_gt (C/‖m‖)
  have lt := (div_lt_iff₀ e).mp h
  have r := b a (a+(l:ℤ) • T)
  rw [p.intervalIntegral_add_zsmul_eq _ _ (fun x y => c.intervalIntegrable _ _),
    natCast_zsmul,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at r
  exact (not_lt.mpr r) lt

theorem boundMode38 {v : ℝ → ℂ} {T : ℝ} (c : Continuous v)
    (p : Function.Periodic v T) (t : T ≠ 0) (a : ℝ)
    (q : (∫ x in a..a+T, v x) = 0) : primitiveBound38 v := by
  let F (r : ℝ) := ∫ x in (0:ℝ)..r, v x
  have j := fun x y : ℝ => c.intervalIntegrable (μ:=volume) x y
  have e : Function.Periodic F T := by
    intro x
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (j 0 x) (j x (x+T)),
      p.intervalIntegral_add_eq x a,q,add_zero]
  obtain ⟨C,b⟩ := (e.isBounded_of_continuous t (intervalIntegral.continuous_primitive j 0)).exists_norm_le
  refine ⟨C+C,fun x y => ?_⟩
  have h : (∫ r in x..y, v r) = F y - F x := by
    apply eq_sub_of_add_eq'
    exact intervalIntegral.integral_add_adjacent_intervals (j 0 x) (j x y)
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (b _ (mem_range_self y)) (b _ (mem_range_self x)))

def shiftMat38 (n : ℕ) : G33 :=
  ⟨!![1,(n:ℤ);0,1],by simp [Matrix.det_fin_two]⟩

theorem return38 (n : ℕ) (a : G33) : a*shiftMat38 n*a⁻¹ ∈ Gamma0 n := by
  rw [gamma33,bottom33]
  have v (i : Fin 2) : (a * shiftMat38 n : G33) 1 i =
      a 1 0 * shiftMat38 n 0 i + a 1 1 * shiftMat38 n 1 i := by
    change (a.val*(shiftMat38 n).val) 1 i = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  rw [v,v]
  refine ⟨-(a 1 0)^2,?_⟩
  change (a 1 0*1+a 1 1*0)*a 1 1 - (a 1 0*n+a 1 1*1)*a 1 0 = _
  ring

theorem atCusp38 (u : Autom33 n h k f) (a : G33) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (line38 (Slash33 h k a f) hy) n := by
  intro x
  have j := congrFun (translateEq38 u (return38 n a)) (point38 x hy)
  rw [slashprod33] at j
  have e : hd33 (shiftMat38 n) (point38 x hy) = 1 := by
    change ((0:ℤ):ℂ)*_+((1:ℤ):ℂ) = 1
    simp
  have z : shiftMat38 n • point38 x hy = point38 (x+n) hy := by
    apply UpperHalfPlane.ext
    rw [sl33,e]
    change (((1:ℤ):ℂ)*_ + ((n:ℤ):ℂ))/1 = _
    apply Complex.ext <;> simp [point38]
  rw [Slash33,z,e,show phase33 h k 1 = 1 by simp [phase33],star_one,one_mul] at j
  exact j

end Spec
end Estimate
end MX19
