import Tone94
import Mathlib.Analysis.PSeries
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

open scoped ContinuousMap
def circle (p : Function.Periodic u d) (j : Continuous u) : C(AddCircle d,ℂ) :=
  ⟨p.lift,(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples d)).continuous_iff.mpr j⟩

theorem normalized [Fact (0 < d)] (p : Function.Periodic u d) (j : Continuous u) (k : ℤ) :
    fourierCoeff (circle p j) k = (1 / d) • cf d k u := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,cf]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [smul_eq_mul,fourier_coe_apply]
  change Complex.exp _ * u x = tone d k x * u x
  unfold tone freq
  push_cast
  congr 2
  ring

theorem reconstruction (hd : 0 < d) (p : Function.Periodic u d) (j : Continuous u)
    {W : ℤ → ℝ} (s : Summable W) {R : ℝ}
    (b : ∀ k, ‖cf d k u‖ ≤ R * W k) (x : ℝ) :
    ‖u x‖ ≤ (1/d) * (R * ∑' k, W k) := by
  let : Fact (0 < d) := ⟨hd⟩
  have v (k : ℤ) : ‖fourierCoeff (circle p j) k‖ ≤ 1/d * (R * W k) := by
    rw [normalized,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/d)]
    exact mul_le_mul_of_nonneg_left (b k) (by positivity)
  have r := (s.hasSum.mul_left R).mul_left (1/d)
  have q := Summable.of_norm_bounded r.summable v
  have a := has_pointwise_sum_fourier_series_of_summable q (x : AddCircle d)
  refine a.norm_le_of_bounded r ?_
  intro k
  simp only [norm_smul, fourier_apply, Circle.norm_coe, mul_one]
  exact v k

def term (d : ℝ) (k : ℤ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1/d:ℝ) • cf d k u)*tone d (-k) x

theorem term_norm (hd : 0 < d) (k : ℤ) (u : ℝ → ℂ) (x : ℝ) :
    ‖term d k u x‖ = (1/d) * ‖cf d k u‖ := by
  rw [term,norm_mul,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/d),toneN,mul_one]

theorem series (hd : 0 < d) (p : Function.Periodic u d) (j : Continuous u)
    (s : Summable (fun k => ‖cf d k u‖)) (x : ℝ) :
    HasSum (fun k => term d k u x) (u x) := by
  let : Fact (0 < d) := ⟨hd⟩
  have q : Summable (fourierCoeff (circle p j)) := by
    apply Summable.of_norm_bounded (s.mul_left (1/d))
    intro k
    rw [normalized,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/d)]
  have a := has_pointwise_sum_fourier_series_of_summable q (x : AddCircle d)
  have eq : (fun k => fourierCoeff (circle p j) k • fourier k (x : AddCircle d)) =
      fun k => term d k u x := by
    funext k
    rw [term,smul_eq_mul,normalized,fourier_coe_apply]
    unfold tone freq
    push_cast
    congr 2
    ring
  rw [eq] at a
  exact a
end MX94
