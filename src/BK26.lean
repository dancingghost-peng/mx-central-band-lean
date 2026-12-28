import Trace26
import Swap26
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
/-- Spectrum complementary to the chosen newvector shell in (3.14).
The positive density test is applied inside the raw complex integral. -/
structure ForwardBK (f : Forms q) (ν : ℕ → ℝ) (T : ℝ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  eig : Ω → ℝ
  u : Ω → ℕ → ℂ
  lower : ∀ o, -(7/64)^2 ≤ eig o
  int : ∀ x y, 0 < x → 0 < y →
    Integrable (fun o => (spectralTest T (eig o):ℂ)*(u o x * star (u o y))) μ
  bk314 : ∀ x y, 0 < x → 0 < y →
    selected f ν T x y + (∫ o, (spectralTest T (eig o):ℂ)*(u o x * star (u o y)) ∂μ) =
      ((if x=y then diagonalT T else 0:ℝ):ℂ) +
      geometricSide q (classic q) (kernelT T) x y
attribute [instance] ForwardBK.ms

namespace ForwardBK
variable (a : ForwardBK f ν T)
def tail : Residual a.μ T where
  u := a.u
  ν := a.eig
  lower := a.lower
  int x y hx hy := by
    have h := (a.int x y hx hy).re
    simpa [wedge,Complex.mul_re] using h

theorem sel_sym (m n : ℕ) : selected f ν T m n = selected f ν T n m := by
  rw [selected_gram,selected_gram]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def symm {m : ℂ → ℂ} {C : ℝ} (g : MellinData (logKernel T) m C) : Positive f ν T where
  Ω := a.Ω
  μ := a.μ
  r := a.tail
  eq x y hx hy := by
    have h := a.bk314 x y hx hy
    have h' := a.bk314 y x hy hx
    rw [← unfold_kernel g _ _ _ hx hy] at h ⊢
    rw [← unfold_kernel g _ _ _ hy hx,symmetric (logKernel T) y x,show (if y=x then diagonalT T else 0) = (if x=y then diagonalT T else 0) by simp only [eq_comm (a:=y) (b:=x)],
      sel_sym y x] at h'
    have e :
        (a.tail.entry x y:ℂ) =
        ((∫ o, (spectralTest T (a.eig o):ℂ)*(a.u o x * star (a.u o y)) ∂a.μ) +
         (∫ o, (spectralTest T (a.eig o):ℂ)*(a.u o y * star (a.u o x)) ∂a.μ))/2 := by
      rw [Residual.entry,← integral_add (a.int x y hx hy) (a.int y x hy hx),
        ← integral_div,← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with o
      change ((spectralTest T (a.eig o)*wedge (a.u o) x y:ℝ):ℂ) = _
      rw [Complex.ofReal_mul,wedge_eq]
      ring
    rw [e]
    linear_combination h/2 + h'/2
end ForwardBK

end Spec

end Estimate
end MX19
