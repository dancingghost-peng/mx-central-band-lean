import Clip93
import Quadratic93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f : ℍ → ℂ} {K : ℝ → ℝ} {M : ℝ}

theorem prod_int (q : Allowed K) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M) (z : ℍ) :
    Integrable (fun w => (K (dist z w):ℂ)*f w) := by
  refine ((row_int q z).mul_const M).mono'
    ((Complex.measurable_ofReal.comp (q.1.comp (measurable_const.dist measurable_id))).mul
      c.measurable).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (q.2 _).1]
  exact mul_le_mul_of_nonneg_left (b w) (q.2 _).1

theorem sq_row (q : Allowed K) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M) (z : ℍ) :
    Integrable (fun w => K (dist z w)*‖f w‖^2) := by
  refine ((row_int q z).mul_const (M^2)).mono'
    (((q.1.comp (measurable_const.dist measurable_id))).mul
      (c.norm.pow 2).measurable).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (q.2 _).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b w) _) (q.2 _).1

theorem conserved (sf : Squarefree n) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (a : Autom33 n false 0 f) (x : H n) (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    let Hf := fun z => ∫ w, kernel z w*‖f w‖^2
    Integrable Hf (area43 n) ∧ (∫ z, Hf z ∂area43 n) = ‖x‖^2 := by
  let F (z : ℍ) := ((‖f z‖^2:ℝ):ℂ)
  have d : Continuous F := Complex.continuous_ofReal.comp (c.norm.pow 2)
  have t (z) : ‖F z‖ ≤ M^2 := by
    simpa [F] using pow_le_pow_left₀ (norm_nonneg _) (b z) 2
  have s : Autom33 n false 0 F := by
    intro g hg z
    unfold F; rw [a g hg z];simp [phase33]
  have h := MX91.symm (g:=fun _ => 1) sf plane d continuous_const s
    (by intro g hg z; simp [phase33]) ⟨_,t⟩ ⟨1,fun _ => by simp⟩
  have j (z : ℍ) : conv profile (fun _ => 1) z = 1 := by
    simpa [conv,kernel,integral_complex_ofReal] using congrArg Complex.ofReal (mass plane z)
  have i (z) : conv profile F z = ((∫ w, kernel z w*‖f w‖^2 : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [conv,F,kernel,Complex.ofReal_mul]
  let := finite sf
  constructor
  · have v : Continuous (fun z => ∫ w, kernel z w*‖f w‖^2) := by
      have q := Complex.continuous_re.comp (cc plane full d t)
      simp only [show conv profile F = _ from funext i,Function.comp_def,Complex.ofReal_re] at q
      exact q
    apply Integrable.of_bound (C:=M^2) <;> try exact v.aestronglyMeasurable
    filter_upwards with z
    have u := cb plane full t z
    rw [i,Complex.norm_real] at u
    exact u
  apply Complex.ofReal_injective
  rw [←error43 e,area43]
  simp_rw [j,i,star_one,mul_one] at h
  simpa only [F,integral_complex_ofReal] using h.symm

theorem schur (sf : Squarefree n) (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (a : Autom33 n false 0 f) (x : H n) (e : (x : ℍ → ℂ) =ᵐ[area43 n] f)
    (j : ℕ) {δ : ℝ} (p : 0 < δ)
    (s : ∀ z : ℍ, (∫ w, profile (dist z w)-clip j (dist z w)) ≤ δ^2) :
    ‖resolvent43 (J n) x - output sf plane c b (allow j)‖ ≤ δ * ‖x‖ := by
  rw [← MX92.match_JJ sf c b a x e]
  have u := (Lp.coeFn_sub _ _).trans
    ((output_ae sf plane c b full).sub (output_ae sf plane c b (allow j)))
  let D := conv profile f - conv (clip j) f
  have i : Integrable (fun z => ‖D z‖^2) (area43 n) := by
    have v : MemLp D (↑(2:ℕ) : ℝ≥0∞) (area43 n) := by simpa using (Lp.memLp _).ae_eq u
    exact v.integrable_norm_pow (by decide)
  obtain ⟨k,l⟩ := conserved sf c b a x e
  apply le_of_sq_le_sq _ (by positivity)
  rw [←error43 u,mul_pow,←l,←integral_const_mul]
  apply integral_mono i (k.const_mul _)
  intro z
  change ‖conv profile f z - conv (clip j) f z‖^2 ≤ _
  rw [conv,conv,←integral_sub (prod_int full c b _) (prod_int (allow j) c b _)]
  simp only [←sub_mul,←Complex.ofReal_sub]
  apply (weighted (row_int (rest j) z) (fun w => ((rest j).2 _).1)
    (sq_row (rest j) c b z) (sq_pos_of_pos p) (s z)).trans
  exact mul_le_mul_of_nonneg_left
    (integral_mono (sq_row (rest j) c b z) (sq_row full c b z)
      (fun w => mul_le_mul_of_nonneg_right (((rest j).2 _).2) (sq_nonneg _))) (sq_nonneg _)
end MX93
