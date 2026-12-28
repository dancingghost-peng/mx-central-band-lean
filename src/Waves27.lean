import Radial27
import Ready27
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

def kernelSign (sgn : ℤ) : ℂ := if sgn=1 then 1 else -1
def mult (v : ℂ) := -4*v^2
def maxPrice (C : ℝ) := max (C^2*π) (π*C)

/-- BK (3.13), classical ODE, convergence. No bound for a transformed test. -/
structure Formulae (d : ℝ) where
  maass : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 → ∀ v : ℂ, |v.im| ≤ 7/64 →
    RawKernel (abscissa d) (kernelSign sgn) (mult v) (waveKernel sgn v) (maassSymbol sgn v)
  hol : ∀ k : ℕ, 2 ≤ k → Even k →
    RawKernel (abscissa d) 1 (((k:ℂ)-1)^2) (holKernel k) (holSymbol k)

variable {p : Test} {χ : ℝ → ℂ} {d C U L E : ℝ} {sgn : ℤ} {j : ℕ}
structure Prepared (p : Test) (χ : ℝ → ℂ) (d C U L E : ℝ) where
  dpos : 0 < d
  dup : d ≤ 1/64
  cnn : 0 ≤ C
  ratio : Ratio d C
  w : Window p (abscissa d) (maxPrice C) U L E
  cut : ∀ x, χ (Real.exp x) = p.f x
  raw : Formulae d

namespace Prepared
variable (b : Prepared p χ d C U L E)
include b in
theorem maass (hs : sgn=1 ∨ sgn= -1) (t : ℝ) (v c : ℂ) (hv : |v.im| ≤ 7/64)
    (hc : ‖c‖ ≤ 1) (hj : j = 0 ∨ ((2:ℝ)^j)^2 ≤ ‖mult v‖) :
    Wave U L E t j (c * transform χ t (waveKernel sgn v)) := by
  let r := b.raw.maass sgn hs v hv
  have m := scaled_line r hc (fun s h => (maass_price b.ratio b.dpos b.dup h hv sgn).trans
    (show C^2*π ≤ maxPrice C from le_max_left ..))
  rw [← coord_pair b.cut]
  exact waveOf b.w (by unfold kernelSign;split <;> simp) (r.ode.log c) m.1 m.2 t hj

include b in
theorem holo {k : ℕ} (hk : 2 ≤ k) (he : Even k) (t : ℝ)
    (hj : j = 0 ∨ ((2:ℝ)^j)^2 ≤ ‖((k:ℂ)-1)^2‖) :
    Wave U L E t j (transform χ t (holKernel k)) := by
  let r := b.raw.hol k hk he
  have m := scaled_line r (show ‖(1:ℂ)‖ ≤ 1 by simp) (fun s h =>
    (hol_price b.ratio b.cnn b.dpos b.dup h hk).trans
      (show π*C ≤ maxPrice C from le_max_right ..))
  have w := waveOf b.w (by simp) (r.ode.log 1) m.1 m.2 t hj
  rwa [coord_pair b.cut,one_mul] at w

include b in
theorem line (hs : sgn=1 ∨ sgn= -1) (t u : ℝ) :
    Wave U L E t (boxJ u) (transformE χ sgn t u) := by
  rw [transformE,← one_mul (transform ..)]
  apply b.maass hs _ _ _ (by norm_num) (by simp)
  by_cases h : boxJ u = 0
  · exact .inl h
  right
  apply (pow_le_pow_left₀ (by positivity) (shell_low u h) 2).trans
  rw [mult,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_abs,mul_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact le_of_eq (by ring)
end Prepared

end Spec

end Estimate
end MX19
