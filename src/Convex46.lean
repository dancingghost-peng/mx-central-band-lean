import Order46
import Strip29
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
variable {L : ℂ → ℂ}
def broad46 := region46 (-1) 2

theorem threeLines46 (hd : ∀ z ∈ broad46, DifferentiableAt ℂ L z)
    (hg : order46 L) {C : ℝ}
    (ha : ∀ z : ℂ, z.re = -1 → ‖L z‖ ≤ C)
    (hb : ∀ z : ℂ, z.re = 2 → ‖L z‖ ≤ C)
    {w : ℂ} (hw : w ∈ broad46) : ‖L w‖ ≤ C := by
  have h : DiffContOnCl ℂ L (Complex.re ⁻¹' Set.Ioo (-1) 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re,closure_Ioo (by norm_num : (-1:ℝ) ≠ 2)]
    exact fun z hz => (hd z hz).differentiableWithinAt
  apply PhragmenLindelof.vertical_strip h _ ha hb hw.1 hw.2
  obtain ⟨j,K,hK,e⟩ := hg
  refine ⟨1,by linarith [Real.pi_gt_three],K*(Real.exp 3 * (j.factorial:ℝ)),?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨K,?_⟩
  rw [eventually_inf_principal]
  apply Eventually.of_forall
  intro z hz
  exact (e z (Set.Ioo_subset_Icc_self hz)).trans (by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hK.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (powerExp46 z (Set.Ioo_subset_Icc_self hz) j) hK.le)

theorem denominator46 (z : ℂ) (h : z ∈ broad46) :
    1 ≤ ‖z+2‖ ∧ 1+|z.im| ≤ 2*‖z+2‖ ∧ ‖z+2‖ ≤ 4*(1+|z.im|) := by
  have a := Complex.re_le_norm (z+2)
  have b := Complex.abs_im_le_norm (z+2)
  have u := Complex.norm_le_abs_re_add_abs_im (z+2)
  norm_num at a b u
  rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ z.re+2)] at u
  exact ⟨by linarith [h.1],by linarith [h.1],by linarith [h.2,abs_nonneg z.im]⟩

theorem convex46 (hd : Differentiable ℂ L) (hg : order46 L)
    (b : growth46 {s : ℂ | s.re = -1 ∨ s.re = 2} L) :
    Analytic46 L (-1) 2 := by
  obtain ⟨j,D,d,p⟩ := b
  let f := fun z : ℂ => L z / (z+2)^j
  have a (z : ℂ) (h : z ∈ broad46) : DifferentiableAt ℂ f z := by
    have y : z+2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (denominator46 z h).1)
    exact (hd z).div (by fun_prop) (pow_ne_zero _ y)
  have c : order46 f := by
    obtain ⟨j₀,C,u,h⟩ := hg
    refine ⟨j₀,C,u,fun z hz => ?_⟩
    unfold f
    rw [norm_div,norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (denominator46 z hz).1)).trans (h z hz)
  have k (z : ℂ) (hz : z.re = -1 ∨ z.re = 2) : ‖f z‖ ≤ D*2^j := by
    have l : z ∈ broad46 := by
      change z.re ∈ Set.Icc (-1:ℝ) 2
      rcases hz with e | e <;> rw [e] <;> norm_num
    have y := denominator46 z l
    unfold f
    rw [norm_div,norm_pow,div_le_iff₀ (by have := y.1;positivity),mul_assoc,← mul_pow]
    exact (p z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y.2.1 _) d.le)
  refine ⟨fun z _ => hd z,j,D*2^j*4^j,by positivity,fun z hz => ?_⟩
  have w := threeLines46 a c (fun z t => k z (.inl t)) (fun z t => k z (.inr t)) hz
  have u := denominator46 z hz
  unfold f at w
  rw [norm_div,norm_pow,div_le_iff₀ (by have := u.1;positivity)] at w
  rw [mul_assoc (D*2^j),← mul_pow]
  exact w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u.2.2 j) (by positivity))

end Spec
end Estimate
end MX19
