import Envelope
noncomputable section
namespace MX19
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Integration by parts n times. The analytic input is the explicit
Gevrey-2 bound C^n (n!)² L^(Dn) / W^n on the normalized transform. -/
theorem gevrey_step {C L W y : ℝ} {D n : ℕ}
    (hc : 0 ≤ C) (hc' : C ≤ L) (hl : 1 ≤ L) (hn : (n:ℝ) ≤ L)
    (hw : L^(D+5) ≤ W)
    (ibp : |y| * W^n ≤ (C*L^D)^n * (n.factorial:ℝ)^2) :
    |y| * (L^2)^n ≤ 1 := by
  have hl0 : 0 < L := by linarith
  have hw0 : 0 < W := (pow_pos hl0 _).trans_le hw
  have hf : (n.factorial:ℝ) ≤ L^n :=
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
      (pow_le_pow_left₀ (by positivity) hn n)
  apply le_of_mul_le_mul_right _ (pow_pos hw0 n)
  calc
    _ = (|y| * W^n) * (L^2)^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ibp (by positivity : 0 ≤ (L^2)^n)
    _ ≤ ((L*L^D)^n * (L^n)^2) * (L^2)^n := by
      gcongr
    _ = (L^(D+5))^n := by rw [pow_add]; ring
    _ ≤ _ := by rw [one_mul]; gcongr

/-- With n = floor L and L = log(2H), this beats every fixed power.
The factor 2 in A allows for rounding. -/
theorem tail_power {A L y : ℝ} {n : ℕ}
    (ha : 0 ≤ A) (hl : Real.exp A ≤ L) (hn : L ≤ 2*(n:ℝ))
    (hs : |y| * (L^2)^n ≤ 1) :
    |y| ≤ Real.exp (-(A*L)) := by
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ Real.exp (A*(2*(n:ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)
    _ = (Real.exp A ^ 2)^n := by
      rw [show A*(2*(n:ℝ)) = (n:ℝ)*(2*A) by ring, Real.exp_nat_mul, two_mul, Real.exp_add, sq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hl _) _

/-- A common perturbation of the normalized lengths from polylogarithmic
support changes. This is a bound on exponents, not on the transforms. -/
theorem loss_drift {t z b v z' f' δ : ℝ} (h : Box t z b v)
    (hz : |z'-z| ≤ δ) (hf : |f'-(z+b-1/2)| ≤ δ) :
    loss z' f' ≤ -61/6400 + 6*δ := by
  have huv := loss_bound h
  obtain ⟨h1,h2⟩ := abs_le.mp hz
  obtain ⟨h3,h4⟩ := abs_le.mp hf
  unfold loss at *
  have hm (x y x' y' d : ℝ) (hu : x' ≤ x+d) (hv : y' ≤ y+d) :
      max x' y' ≤ max x y + d := max_le
    (hu.trans (add_le_add_left (le_max_left _ _) _))
    (hv.trans (add_le_add_left (le_max_right _ _) _))
  have hA := hm (3*z/2+(z+b-1/2)/2-1/2) (3*z/2-1/2+7/64*(z+b-1/2+z))
    (3*z'/2+f'/2-1/2) (3*z'/2-1/2+7/64*(f'+z')) (2*δ) (by linarith) (by linarith)
  have hB := hm (1/4-z) 0 (1/4-z') 0 δ (by linarith) (by linarith)
  have hC := hm (2*(z+b-1/2)-z/2) 0 (2*f'-z'/2) 0 (3*δ) (by linarith) (by linarith)
  linarith
end MX19
