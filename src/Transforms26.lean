import BK26
import Basis26
import BM26
import Seven26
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
def order (ν : ℝ) : ℂ := if ν < 0 then Complex.I*Real.sqrt (-ν) else (Real.sqrt ν:ℂ)
def besselK (z : ℂ) (x : ℝ) : ℂ :=
  ∫ u : ℝ in Set.Ioi 0, (Real.exp (-x*Real.cosh u):ℂ)*Complex.cosh (z*u)
def evenJ (x : ℝ) (v : ℂ) :=
  if v = 0 then -4 * deriv (fun z : ℂ => besselJ z x) 0 else
    (π:ℂ)*Complex.I / Complex.sinh (π*v) *
      (besselJ (2*Complex.I*v) x - besselJ (-2*Complex.I*v) x)
def waveKernel (sgn : ℤ) (v : ℂ) (y : ℝ) :=
  if sgn = 1 then evenJ (4*π*y) v
  else 4 * Complex.cosh (π*v) * besselK (2*Complex.I*v) (4*π*y)
def holKernel (k : ℕ) (y : ℝ) :=
  2*(π:ℂ)*Complex.I^k*besselJ ((k:ℂ)-1) (4*π*y)
def transform (χ : ℝ → ℂ) (t : ℝ) (J : ℝ → ℂ) :=
  pair (fun x => shiftTest χ t (Real.exp x)) (fun x => J (Real.exp x))
def transformD (χ : ℝ → ℂ) (sgn : ℤ) (hol : Bool) (k : ℕ) (ν : ℝ) (par : ℝ) (t : ℝ) : ℂ :=
  if hol then transform χ t (holKernel k)
  else (if sgn = 1 then 1 else (par:ℂ)) * transform χ t (waveKernel sgn (order ν))
def transformE (χ : ℝ → ℂ) (sgn : ℤ) (t u : ℝ) := transform χ t (waveKernel sgn u)
theorem agree_real (x t : ℝ) (ht : t ≠ 0) :
    evenJ (4*π*x) (t:ℂ) = jPlus x t := by
  simp [evenJ,ht,jPlus]
theorem zero_mode (x : ℝ) :
    waveKernel 1 0 x = -4 * deriv (fun z : ℂ => besselJ z (4*π*x)) 0 := by
  simp [waveKernel,evenJ]

end Spec

end Estimate
end MX19
