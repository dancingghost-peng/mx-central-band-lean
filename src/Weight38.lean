import Chart38
import Double36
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

theorem contSlash38 (v : Continuous f) (h : Bool) (k : ℕ) (b : G33) :
    Continuous (Slash33 h k b f) := by
  have t : Continuous (hd33 b) := by unfold hd33;fun_prop
  have e : Continuous (fun z => phase33 h k (hd33 b z)) := by
    simp only [phase33,if_neg (nzden33 b _)]
    exact (t.div t.star (fun z => star_ne_zero.mpr (nzden33 b z))).pow _
  exact e.star.mul (v.comp (gIso36 b).continuous)

theorem normalize38 (b : G33) (z : ℍ) (j : ℕ) :
    star (phase33 true (2*j) (hd33 b z)) * ((b • z : ℍ).im:ℂ)^j =
    (z.im:ℂ)^j / hd33 b z ^ (2*j) := by
  have n := nzden33 b z
  have s : star (hd33 b z) ≠ 0 := star_ne_zero.mpr n
  have m : (b • z : ℍ).im = z.im / Complex.normSq (hd33 b z) := by
    rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply]
    rfl
  rw [phase33,if_neg n,if_pos rfl,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    star_pow,star_div₀,star_star,m,Complex.ofReal_div,Complex.normSq_eq_conj_mul_self,pow_mul,
    ← div_pow,← mul_pow]
  congr 1
  change star (hd33 b z) / _ * (_ / (star (hd33 b z) * _)) = _
  field_simp

theorem Hol38.slash (v : Hol38 k f) (e : Even k) (b : G33) :
    Hol38 k (Slash33 true k b f) := by
  obtain ⟨F,hF,t⟩ := v
  let D := fun z : ℂ => (b 1 0:ℂ)*z+b 1 1
  let A := fun z : ℂ => (b 0 0:ℂ)*z+b 0 1
  refine ⟨fun z => F (A z/D z) / D z ^ k,fun z hz => ?_,fun z => ?_⟩
  · let w : ℍ := ⟨z,hz⟩
    have nz : D z ≠ 0 := nzden33 b w
    have p : 0 < (A z / D z).im := by
      rw [show A z / D z = (b • w : ℍ) from (sl33 b w).symm]
      exact (b • w : ℍ).im_pos
    have vD : DifferentiableAt ℂ D z := by unfold D;fun_prop
    have vA : DifferentiableAt ℂ A z := by unfold A;fun_prop
    exact ((hF _ p).comp z (vA.div vD nz)).div (vD.pow _) (pow_ne_zero _ nz)
  rw [Slash33,t,← mul_assoc]
  obtain ⟨j,hj⟩ := e
  rw [show k = 2*j by omega,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    normalize38,sl33]
  change _ / _ * F (A z/D z) = _ * (F (A z/D z)/hd33 b z ^ (2*j))
  ring

end Spec
end Estimate
end MX19
