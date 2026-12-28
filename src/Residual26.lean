import Literature25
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
def wedge (u : ℕ → ℂ) (m n : ℕ) :=
  (u m).re * (u n).re + (u m).im * (u n).im

theorem wedge_eq (u : ℕ → ℂ) (m n : ℕ) :
    (wedge u m n : ℂ) = (u m * star (u n) + u n * star (u m))/2 := by
  apply Complex.ext <;> simp [wedge] <;> ring

theorem wedge_form (u : ℕ → ℂ) (s : Finset ℕ) (c : ℕ → ℝ) (a : ℝ) :
    form s c (fun m n => a * wedge u m n) =
      a * ((∑ i ∈ s, c i * (u i).re)^2 + (∑ i ∈ s, c i * (u i).im)^2) := by
  simp only [form,wedge,sq,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  ring

structure Residual (μ : Measure Ω) (T : ℝ) where
  u : Ω → ℕ → ℂ
  ν : Ω → ℝ
  lower : ∀ o, -(7/64)^2 ≤ ν o
  int : ∀ i j : ℕ, 0 < i → 0 < j →
    Integrable (fun o => spectralTest T (ν o)*wedge (u o) i j) μ

namespace Residual
variable {T : ℝ} (r : Residual μ T)
def entry (i j : ℕ) := ∫ o, spectralTest T (r.ν o) * wedge (r.u o) i j ∂μ

theorem positive (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℝ) :
    0 ≤ form s c r.entry := by
  have hi (i) (a : i ∈ s) (j) (b : j ∈ s) :=
    (r.int i j (hs i a) (hs j b)).const_mul (c i*c j)
  simp only [form,entry,← integral_const_mul]
  have eq (i) (a : i ∈ s) := (integral_finsetSum s (hi i a)).symm
  apply le_trans (b:=∑ i ∈ s, ∫ o, ∑ j ∈ s, c i * c j * (spectralTest T (r.ν o) * wedge (r.u o) i j) ∂μ)
    _ (le_of_eq (sum_congr rfl fun i h => (eq i h).symm))
  rw [← integral_finsetSum s (fun i a => integrable_finsetSum _ (hi i a))]
  apply integral_nonneg
  intro o
  change 0 ≤ form s c (fun i j => spectralTest T (r.ν o)*wedge (r.u o) i j)
  rw [wedge_form]
  have nn : 0 ≤ spectralTest T (r.ν o) := by
    unfold spectralTest
    apply mul_nonneg (Real.exp_pos _).le
    apply prod_nonneg
    intro i _
    nlinarith [r.lower o, Nat.cast_nonneg (α:=ℝ) i]
  positivity
end Residual

end Spec

end Estimate
end MX19
