import Positive26
import Drappeau26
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

variable {q : ℕ} {T : ℝ} {f : Forms q} {ν : ℕ → ℝ}
def selected (f : Forms q) (ν : ℕ → ℝ) (T : ℝ) (m n : ℕ) :=
  ∑ i ∈ f.I, (spectralTest T (ν i) : ℂ) *
    (f.a i * f.eig i m * star (f.a i * f.eig i n : ℂ))
theorem selected_gram (m n : ℕ) :
    selected f ν T m n =
      (gram f.I (tracedWeight f.family.w ν T) f.eig m n : ℂ) := by
  unfold selected gram
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp only [Forms.family,tracedWeight,star_mul',Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

/-- Symmetrized positive trace (3.14), before the positivity argument. -/
structure Positive (f : Forms q) (ν : ℕ → ℝ) (T : ℝ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  r : Residual μ T
  eq : ∀ m n : ℕ, 0 < m → 0 < n →
    selected f ν T m n + (r.entry m n:ℂ) =
    ((if m = n then diagonalT T else 0 : ℝ):ℂ) +
      geometricSide q (classic q) (kernelT T) m n

attribute [instance] Positive.ms
structure Kernel (f : Forms q) (T : ℝ) where
  ν : ℕ → ℝ
  pos : Positive f ν T
  m : ℂ → ℂ
  C : ℝ
  ht : 1 ≤ T
  bound : ∀ i ∈ f.I, -(7/64)^2 ≤ ν i ∧ ν i ≤ T^2
  sm : ContDiff ℝ ∞ (logKernel T)
  mg : MellinData (logKernel T) m C

def Kernel.trace (a : Kernel f T) :
    FullTrace q (logKernel T) f.I (tracedWeight f.family.w a.ν T) f.eig (diagonalT T) where
  rest := a.pos.r.entry
  trace m n hm hn := by
    rw [Complex.ofReal_add,← selected_gram,unfold_kernel a.mg _ _ _ hm hn]
    exact a.pos.eq m n hm hn
  positive := a.pos.r.positive

def Kernel.level (a : Kernel f T) : NewLevel q where
  T := T
  C := a.C
  m := a.m
  I := f.I
  w := f.family.w
  ν := a.ν
  eig := f.eig
  ht := a.ht
  hk := a.sm
  mg := a.mg
  tr := a.trace
  hw := f.family.hw
  hν := a.bound
  mul := f.hecke

end Spec

end Estimate
end MX19
