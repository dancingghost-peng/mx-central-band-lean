import LogWave
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
def Nice (f : ℝ → ℂ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

theorem poisson_one {f : ℝ → ℂ} (hf : Nice f) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n := by
  let g := hf.2.toSchwartzMap hf.1
  simpa [SchwartzMap.fourier_coe] using! g.tsum_eq_tsum_fourier 0

theorem samples {f : ℝ → ℂ} (hf : Nice f) :
    Summable (fun n : ℤ => 𝓕 f n) := by
  let g := hf.2.toSchwartzMap hf.1
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
    (((𝓕 g).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

def partialY (F : ℝ → ℝ → ℂ) (n : ℤ) (x : ℝ) := 𝓕 (F x) (n:ℝ)

/-- Support on the first physical coordinate is finite on the integer lattice.
No decay or summation claim about Poisson frequencies is assumed. -/
structure PSReady (F : ℝ → ℝ → ℂ) (S : Finset ℤ) : Prop where
  slices : ∀ x, Nice (F x)
  transformed : ∀ n, Nice (partialY F n)
  outside : ∀ i : ℤ, i ∉ S → ∀ y : ℝ, F i y = 0

theorem poisson_two {F : ℝ → ℝ → ℂ} {S : Finset ℤ} (h : PSReady F S) :
    (∑ i ∈ S, ∑' j : ℤ, F i j) =
    ∑' n : ℤ, ∑' m : ℤ, 𝓕 (partialY F n) (m:ℝ) := by
  calc
    _ = ∑ i ∈ S, ∑' n : ℤ, 𝓕 (F i) n := sum_congr rfl fun i _ => poisson_one (h.slices i)
    _ = ∑' n : ℤ, ∑ i ∈ S, 𝓕 (F i) n :=
      (Summable.tsum_finsetSum (f:=fun i n : ℤ => 𝓕 (F i) n) (fun i _ => samples (h.slices i))).symm
    _ = _ := by
      apply tsum_congr
      intro n
      rw [← poisson_one (h.transformed n)]
      symm
      apply tsum_eq_sum
      intro i hi
      simp [partialY,Real.fourier_real_eq,h.outside i hi]

theorem log_subst (f : ℝ → ℂ) {Y : ℝ} (hy : 0 < Y)
    (h0 : ∀ x ≤ 0, f x = 0) :
    (∫ x, f x) = ∫ u, ((Y * Real.exp u:ℝ):ℂ) * f (Y * Real.exp u) := by
  let g := fun u : ℝ => Y * Real.exp u
  have he : g '' Set.univ = Set.Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,_,rfl⟩
      exact mul_pos hy (Real.exp_pos _)
    · intro hx
      refine ⟨Real.log (x/Y),Set.mem_univ _,?_⟩
      unfold g
      rw [Real.exp_log (div_pos hx hy),mul_div_cancel₀ _ hy.ne']
  have hd (x : ℝ) : HasDerivAt g (g x) x := (Real.hasDerivAt_exp x).const_mul _
  have hi : Set.InjOn g Set.univ :=
    fun _ _ _ _ h => Real.exp_injective (mul_left_cancel₀ hy.ne' h)
  have hz := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hi f
  rw [he,setIntegral_univ,setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioi (0:ℝ))
    (fun x hx => h0 x (le_of_not_gt hx))] at hz
  simpa only [g,abs_of_pos (mul_pos hy (Real.exp_pos _)),Complex.real_smul] using hz
end MX18
