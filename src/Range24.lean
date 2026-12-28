import Scale24
import Price23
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


def orders (H B : ℝ) (h : 0 ≤ H) (b : 0 ≤ B) : Schedule 224 where
  H := H
  B := B
  a := 200
  b := 16
  n := 102
  hh := h
  hb := b
  order := by decide
  degree := by decide

variable {t z b v : ℝ}
theorem thin_exponents (bx : MX19.Box t z b v)
    {f s y δ e : ℝ} (hf : f = z+b-1/2) (hs : s ≤ f) (hy : y ≤ f+z+e)
    (he : 0 ≤ e) (hd : 13/100 ≤ δ) :
    7/64 + max (-δ) (s/2+y-2*z) ≤ -33/1600+e ∧
    max 0 (s/2+y-2*z) ≤ e := by
  have h := (other_branches bx).1
  rw [← hf] at h
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem widened_loss (bx : MX19.Box t z b v) (f u d l e : ℝ)
    (hf : f = z+b-1/2) (he : 0 ≤ e) (hd : 0 ≤ d) (hd' : d ≤ f+z+e)
    (hl : l ≤ f+z+e) (hu : u ≤ 2*f+2*e) (hc : u ≤ f+e+max (d-z) 0)
    (hs : e ≤ 1/500000) :
    (u+l)/2 - b + (7/64)*max (2*(f+z)-d-l) 0 +
      max (1/4-z) 0 + max ((u+max l (f+d)-2*z)/2) 0 +
      (227+204+1)*e ≤ -1/125 := by
  linarith only [widened23 bx f u d l e hf he hd hd' hl hu hc,hs]
end Estimate
end MX19
