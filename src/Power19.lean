import Envelope
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Here u,d,l are the exponents of A_B,B,F. The last term reserves
two powers of F/F₀ from the Fourier decay, including the upper tail. -/
def spectralExponent (z b f u d l : ℝ) :=
  (u+l)/2 - b + (7/64)*max (2*(f+z)-d-l) 0 +
  max (1/4-z) 0 + max ((u+max l (f+d)-2*z)/2) 0 -
  2*max (l-(f+z)) 0

variable {t z b v : ℝ}

theorem power19 (box : Box t z b v) (f u d l : ℝ)
    (hf : f = z+b-1/2) (hd : 0 ≤ d) (hd' : d ≤ f+z)
    (hu : u ≤ 2*f) (hc : u ≤ f+max (d-z) 0) :
    spectralExponent z b f u d l ≤ -61/6400 - max (l-(f+z)) 0 := by
  have hp : 0 ≤ f := by linarith [(lengths box).2.1]
  let e := max (l-(f+z)) 0
  have he : 0 ≤ e := le_max_right _ _
  have he' : l-(f+z) ≤ e := le_max_left _ _
  have h₁ : (u+l)/2-b+7/64*max (2*(f+z)-d-l) 0 ≤
      max (3*z/2+f/2-1/2) (3*z/2-1/2+7/64*(f+z)) + e/2 := by
    rcases le_total (2*(f+z)-d-l) 0 with h|h
    · rw [max_eq_right h]; exact le_trans (by linarith : _ ≤ 3*z/2+f/2-1/2+e/2)
        (add_le_add_left (le_max_left _ _) _)
    rw [max_eq_left h]
    rcases le_total d z with hdz|hdz
    · rw [max_eq_right (sub_nonpos.mpr hdz)] at hc
      exact le_trans (by linarith : _ ≤ 3*z/2-1/2+7/64*(f+z)+e/2)
        (add_le_add_left (le_max_right _ _) _)
    · rw [max_eq_left (sub_nonneg.mpr hdz)] at hc
      exact le_trans (by linarith : _ ≤ 3*z/2+f/2-1/2+e/2)
        (add_le_add_left (le_max_left _ _) _)
  have h₂ : max ((u+max l (f+d)-2*z)/2) 0 ≤ max (2*f-z/2) 0 + e/2 := by
    refine max_le ?_ (by linarith [le_max_right (2*f-z/2) 0])
    have h : max l (f+d) ≤ 2*f+z+e := max_le (by linarith) (by linarith)
    linarith [le_max_left (2*f-z/2) 0]
  have hb := loss_bound box
  rw [← hf,loss] at hb
  unfold spectralExponent
  unfold e at *
  linarith only [h₁,h₂,hb]

/-- Missing-P loss from both large sieve lengths, before simplifying. -/
theorem dropped19 (box : Box t z b v) (f s m : ℝ)
    (hf : f = z+b-1/2) (hm : 0 ≤ m) (hm' : m ≤ f)
    (hs : m+13/100 ≤ s) :
    7/64 + m/2 - s + max (f-z+s) 0 ≤ -33/1600 := by
  have h := (other_branches box).1
  rw [← hf] at h
  simp only [max_def]
  split_ifs <;> linarith

theorem hol19 (box : Box t z b v) (f s m : ℝ)
    (hf : f = z+b-1/2) (hm : 0 ≤ m) (hm' : m ≤ f) (hs : m ≤ s) :
    m/2 - s + max (f-z+s) 0 ≤ 0 := by
  have h := (other_branches box).1
  rw [← hf] at h
  simp only [max_def]
  split_ifs <;> linarith
end MX19
