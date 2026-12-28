import Base33
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

open Matrix
variable {n : ℕ}
def frickeMat33 (hn : n ≠ 0) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![0,-1;(n:ℝ),0] (by simp [det_fin_two,hn])
def W33 (hn : n ≠ 0) (z : ℍ) := frickeMat33 hn • z
theorem wcoe33 (hn : n ≠ 0) (z : ℍ) :
    (W33 hn z : ℂ) = -1 / (n * (z:ℂ)) := by
  have hd : 0 < (frickeMat33 hn).det.val := by
    change 0 < det !![0,-1;(n:ℝ),0]
    simp [det_fin_two,Nat.pos_of_ne_zero hn]
  rw [W33,UpperHalfPlane.coe_smul_of_det_pos hd]
  change (((0:ℝ):ℂ)*z+((-1:ℝ):ℂ)) / (((n:ℝ):ℂ)*z+((0:ℝ):ℂ)) = _
  simp
theorem wtwice33 (hn : n ≠ 0) (z : ℍ) : W33 hn (W33 hn z) = z := by
  apply UpperHalfPlane.ext
  rw [wcoe33,wcoe33]
  field_simp

theorem wconj33 (hn : n ≠ 0) {g : G33} (hg : g ∈ Gamma0 n) :
    ∃ b ∈ Gamma0 n, ∀ z : ℍ, W33 hn (g • z) = b • W33 hn z := by
  obtain ⟨c,hc⟩ := gamma33.mp hg
  let b : G33 := ⟨!![g 1 1,-c;-(n:ℤ)*g 0 1,g 0 0],by
    have ht := g.property
    rw [det_fin_two] at ht ⊢
    change g 0 0*g 1 1 - g 0 1*g 1 0 = 1 at ht
    rw [hc] at ht
    change g 1 1*g 0 0 - -c * (-(n:ℤ)*g 0 1) = 1
    linear_combination ht⟩
  refine ⟨b,gamma33.mpr ⟨-g 0 1,by change -(n:ℤ)*g 0 1 = _;ring⟩,?_⟩
  have eq : frickeMat33 hn * SpecialLinearGroup.mapGL ℝ g =
      SpecialLinearGroup.mapGL ℝ b * frickeMat33 hn := by
    apply Units.ext
    change !![0,-1;(n:ℝ),0] * g.val.map (algebraMap ℤ ℝ) =
      b.val.map (algebraMap ℤ ℝ) * !![0,-1;(n:ℝ),0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,b,hc] <;> ring
  intro z
  change frickeMat33 hn • (SpecialLinearGroup.mapGL ℝ g • z) =
    SpecialLinearGroup.mapGL ℝ b • (frickeMat33 hn • z)
  rw [← mul_smul,← mul_smul,eq]

end Spec

end Estimate
end MX19
