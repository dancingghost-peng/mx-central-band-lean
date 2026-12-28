import TraceLaw33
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
variable {n k : ℕ} {h : Bool}
theorem wcoc33 (hn : n ≠ 0) {g : G33} (hg : g ∈ Gamma0 n) :
    ∃ b ∈ Gamma0 n, ∀ z : ℍ, W33 hn (g • z) = b • W33 hn z ∧
      hd33 b (W33 hn z) * (z:ℂ) = ((g • z : ℍ):ℂ) * hd33 g z := by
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
  constructor
  · change frickeMat33 hn • (SpecialLinearGroup.mapGL ℝ g • z) =
      SpecialLinearGroup.mapGL ℝ b • (frickeMat33 hn • z)
    rw [← mul_smul,← mul_smul,eq]
  rw [sl33,div_mul_cancel₀ _ (nzden33 _ _),hd33,wcoe33]
  change (((-(n:ℤ)*g 0 1:ℤ):ℂ)*(-1/(n*(z:ℂ))) + (g 0 0:ℂ))*z = _
  push_cast
  rw [add_mul]
  field_simp [z.ne_zero]
  ring

theorem wauto33 (sf : Squarefree n) {f : ℍ → ℂ} (u : Autom33 n h k f) :
    Autom33 n h k (fun z => star (phase33 h k z) * f (W33 sf.ne_zero z)) := by
  intro g hg z
  obtain ⟨b,hb,e⟩ := wcoc33 sf.ne_zero hg
  obtain ⟨ew,ed⟩ := e z
  dsimp only
  rw [ew,u _ hb]
  have t := congrArg (phase33 h k) ed
  rw [mult33 (nzden33 _ _) z.ne_zero,mult33 (g • z).ne_zero (nzden33 _ _)] at t
  have r := unitphase33 h k ((g • z : ℍ):ℂ)
  have s := unitphase33 h k (z:ℂ)
  generalize phase33 h k ((g • z : ℍ):ℂ) = A, phase33 h k (z:ℂ) = B,
    phase33 h k (hd33 b (W33 sf.ne_zero z)) = C, phase33 h k (hd33 g z) = D,
    f (W33 sf.ne_zero z) = y at *
  linear_combination star A * star B * y * t + star B * D * y * r - star A * C * y * s

end Spec

end Estimate
end MX19
