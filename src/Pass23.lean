import Track23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

open MX ArithmeticFunction
variable {C : Finset Four} {Q : Finset ℕ}

theorem cross_scale (h : Cover C Q) (p : Test) (X R : ℕ) (N : Finset ℕ)
    (W : ℕ → ℝ) (r : ℤ) (k j j' : ℕ) (i i' : ℤ) (a : ℝ) :
    cross23 h p X R N (fun n => a * W n) r k j j' i i' =
      (a:ℂ) * cross23 h p X R N W r k j j' i i' := by
  simp only [cross23,Complex.ofReal_mul,mul_sum,mul_assoc]

def orient (neg : Bool) (g : ℤ → ℂ) (l : ℕ) :=
  if neg then star (g (-(l:ℤ))) else g l

namespace Track23
variable {b : Strip23} (t : Track23 b)
def take (neg : Bool) :=
  ∑ d ∈ b.D, ∑ l ∈ b.S, ∑ k ∈ b.K, if k.Coprime b.r.natAbs then
    b.φ.f (Real.log (k*b.P:ℕ)) * b.V.read (l/b.Y) * orient neg (t.coeff d k) l else 0

structure Reads (neg : Bool) : Prop where
  source : ∀ d ∈ b.D, ∀ x : ℝ, b.src.p d x = if neg then
    (t.a.test (t.i d) (t.i' d) x).dual else t.a.test (t.i d) (t.i' d) x
  index : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = if neg then -(t.signIndex d) else t.signIndex d

variable {t} {neg : Bool}
theorem take_eq (h : t.Reads neg) : t.take neg = b.block := by
  unfold take Strip23.block
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  simp only [Strip23.raw, Strip23.test,h.source d hd,h.index d hd,orient,coeff,rawTest]
  cases neg <;> simp [reverse_dual]

theorem to_seven (h : t.Reads neg) (m : ℕ) :
    t.take neg = ∫ y : ℝ, ∑ s ∈ b.r.natAbs.divisors, (moebius s:ℂ) *
      ∫ w : Plane, (allowance (physical b.D (b.F y) (m+3)) m w:ℂ) *
        atom23 (s*b.P) b.X b.sgn b.D b.S (b.F y) b.A b.φ m w :=
  (take_eq h).trans (b.block_to_seven m)

theorem bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    (h : t.Reads neg) (s : b.Spectra m μ) (hi : Integrable s.price) :
    ‖t.take neg‖ ≤ ∫ y : ℝ, s.price y := by
  rw [take_eq h]
  exact s.bound hi
end Track23
end MX19
