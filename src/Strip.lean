import Synthesis
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

def height : ℝ := 2/π
theorem height_pos : 0 < height := by unfold height; positivity

def row (m : ℂ → ℂ) (y t : ℝ) := m (t + (y:ℂ)*Complex.I)

/-- In the Bessel application m(z) = 2 K̂(1 + 4πiz). Only one ordinary,
absolutely convergent inverse and untwisted one-dimensional symbol data. -/
structure Raw (H : ℝ → ℂ) (m : ℂ → ℂ) (C : ℝ) : Prop where
  holo : DifferentiableOn ℂ m {z | z.im ∈ Icc 0 height}
  pos : 0 ≤ C
  bd : ∀ y ∈ Icc 0 height, ∀ t, ‖row m y t‖ ≤ C
  van : ∀ y ∈ Ioc 0 height, ∀ s : ℝ, |s| = 1 →
    Tendsto (fun n : ℕ => row m y (s*n)) atTop (𝓝 0)
  left : SymbolBound (row m height) 8 C
  int : Integrable (row m height)
  inv : ∀ x, H x = (Real.exp (7/2*x):ℂ) * 𝓕 (row m height) x

variable {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ}

def twistC (m : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  m z * Complex.exp (-2 * (π:ℂ) * x * z * Complex.I)

theorem twist_eval (m : ℂ → ℂ) (x t y : ℝ) :
    row (twistC m x) y t =
      (Real.exp (2*π*y*x):ℂ) * translate (row m y) x t := by
  simp only [row,twistC,translate,Real.fourierChar_apply,Complex.ofReal_exp]
  have he : -2 * (π:ℂ) * x * (t + (y:ℂ)*Complex.I) * Complex.I =
      ↑(2*π*y*x) + ↑(2*π * -(x*t)) * Complex.I := by
    push_cast
    linear_combination (-2 * (π:ℂ) * x * y) * Complex.I_sq
  rw [he,Complex.exp_add]; ring

theorem Raw.ct (h : Raw H m C) (y : ℝ) (hy : y ∈ Icc 0 height) :
    Continuous (row m y) := by
  apply h.holo.continuousOn.comp_continuous (f := fun t : ℝ => (t:ℂ) + y*Complex.I)
  · fun_prop
  · intro t; simpa using hy

theorem Raw.holo_twist (h : Raw H m C) (x : ℝ) :
    DifferentiableOn ℂ (twistC m x) {z | z.im ∈ Icc 0 height} := by
  apply h.holo.mul
  fun_prop

def side (m : ℂ → ℂ) (x t : ℝ) :=
  ∫ y in 0..height, row (twistC m x) y t

theorem Raw.bound_side (h : Raw H m C) (x t y : ℝ) (hy : y ∈ Icc 0 height) :
    ‖row (twistC m x) y t‖ ≤ Real.exp (4*|x|)*C := by
  rw [twist_eval,translate,norm_mul,norm_mul,Circle.norm_coe,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ (h.bd y hy t) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have e : 2*π*height = 4 := by unfold height; field_simp; ring
  calc
    _ ≤ 2*π*height*|x| := by
      exact (mul_le_mul_of_nonneg_left (le_abs_self x)
        (mul_nonneg (by positivity) hy.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 (by positivity)) (abs_nonneg _))
    _ = _ := by rw [e]

theorem Raw.side_le (h : Raw H m C) (x t : ℝ) :
    ‖side m x t‖ ≤ Real.exp (4*|x|)*C*height := by
  have ha := height_pos.le
  unfold side
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=height) (f:=fun y => row (twistC m x) y t)
    (fun y hy => h.bound_side x t y (Ioc_subset_Icc_self (by simpa [uIoc_of_le ha] using hy)))
  simpa [abs_of_nonneg ha] using he

theorem Raw.side_lim (h : Raw H m C) (x s : ℝ) (hs : |s| = 1) :
    Tendsto (fun n : ℕ => side m x (s*n)) atTop (𝓝 0) := by
  simp only [side,intervalIntegral.integral_of_le height_pos.le]
  have Hc (t : ℝ) : ContinuousOn (fun y => row (twistC m x) y t) (Ioc 0 height) := by
    apply (h.holo_twist x).continuousOn.comp
      (f := fun y : ℝ => (t:ℂ) + y*Complex.I) (by fun_prop)
    intro y hy
    simpa using (Ioc_subset_Icc_self hy)
  have hD := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 height))
    (F := fun n : ℕ => fun y => row (twistC m x) y (s*n)) (f := fun _ => (0:ℂ))
    (fun _ => Real.exp (4*|x|)*C) (fun n => (Hc _).aestronglyMeasurable measurableSet_Ioc)
    (integrableOn_const (by simp)) (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact h.bound_side _ _ _ (Ioc_subset_Icc_self hy)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [twist_eval,translate,norm_mul,Circle.norm_coe,mul_one]
      simpa using ((h.van y hy s hs).norm.const_mul ‖(Real.exp (2*π*y*x):ℂ)‖))
  simpa using hD

end MX18
