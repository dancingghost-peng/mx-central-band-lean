import Step67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open Real
def col (B c : ℕ) (sg : ℤ) (m n : ℕ) :=
  if c.Coprime B then kreis B c sg m n else 0

theorem col_rec (hp : p.Prime) (hc : 0 < c) (hb : B.Coprime p)
    (hs : sg=1 ∨ sg= -1) (m n : ℕ) :
    col (p*B) c sg m n =
    (if p ∣ m then (p:ℂ)*col B c sg (m/p) n else 0) - col B (p*c) sg m (p*n) := by
  by_cases h : c.Coprime B
  · have hu := Nat.coprime_mul_iff_right.mpr ⟨hb,h.symm⟩
    unfold col
    rw [if_pos h,if_pos hu.symm,kreis_lift hp hc hu hs,sub_sub_cancel]
    split <;> split <;> first | rfl | solve_by_elim [Nat.coprime_mul_iff_right.mp,Nat.coprime_mul_iff_right.mpr] | simp_all [Nat.coprime_mul_iff_right]
  · simp [col,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_left,h]

def summand (W B : ℕ) (sg : ℤ) (m n : ℕ) (F : ℝ → ℂ) (c : ℕ) :=
  if 0 < c ∧ W ∣ c then
    kernel W B sg m n c / (c:ℂ) * F (√((m:ℝ)*n)/c/√B) else 0

theorem kernel_col (W B c : ℕ) (sg : ℤ) (m n : ℕ) :
    kernel W B sg m n c = col B c sg m n / (√B:ℂ) := by
  simp only [kernel,col,ite_div,zero_div]

theorem arg_hi (hp : 0 < p) (m n c B : ℕ) (hc : 0 < c) (hb : 0 < B) :
    √((m:ℝ)*(↑(p*n):ℝ))/(↑(p*c):ℝ)/√B = √((m:ℝ)*n)/c/√(↑(p*B):ℝ) := by
  push_cast
  rw [show (m:ℝ)*(p*n) = p*(m*(n:ℝ)) by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_mul (show 0 ≤ (p:ℝ) by positivity)]
  rw [show (p:ℝ)*(c:ℝ) = (√p*√p)*c by rw [Real.mul_self_sqrt (by positivity)]]
  field_simp

theorem arg_lo (hp : 0 < p) (hd : p ∣ m) (n c B : ℕ) :
    √((↑(m/p):ℝ)*n)/c/√B = √((m:ℝ)*n)/c/√(↑(p*B):ℝ) := by
  rw [Nat.cast_div_charZero hd,Nat.cast_mul,div_mul_eq_mul_div,
    Real.sqrt_div (by positivity),Real.sqrt_mul (show 0 ≤ (p:ℝ) by positivity)]
  ring

theorem step (hB : 0 < B) (hp : p.Prime) (hb : B.Coprime p)
    (hs : sg=1 ∨ sg= -1) (W m n : ℕ) (F : ℝ → ℂ) (c : ℕ) :
    summand W (p*B) sg m n F c = (√p:ℂ) *
      ((if p ∣ m then summand W B sg (m/p) n F c else 0) -
        summand (p*W) B sg m (p*n) F (p*c)) := by
  have he : (0 < p*c ∧ p*W ∣ p*c) ↔ (0 < c ∧ W ∣ c) := by
    rw [Nat.mul_dvd_mul_iff_left hp.pos,Nat.mul_pos_iff_of_pos_left hp.pos]
  unfold summand
  simp only [he,kernel_col]
  by_cases hc : 0 < c ∧ W ∣ c
  · simp only [if_pos hc,col_rec hp hc.1 hb hs,arg_hi hp.pos m n c B hc.1 hB]
    have hcp := hc.1
    have hpos := hp.pos
    have hh : (√p:ℂ)*(√p:ℂ) = p := by exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ (p:ℝ))
    by_cases hd : p ∣ m
    · rw [if_pos hd,if_pos hd,arg_lo hp.pos hd]
      simp only [Nat.cast_mul,Real.sqrt_mul (show 0 ≤ (p:ℝ) by positivity),Complex.ofReal_mul]
      rw [← hh]
      have hh' : (√p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hb' : (√B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp
      <;> ring
    · simp only [if_neg hd,Nat.cast_mul,Real.sqrt_mul (show 0 ≤ (p:ℝ) by positivity),Complex.ofReal_mul]
      rw [← hh]
      have hh' : (√p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hb' : (√B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp
      <;> ring
  · simp [hc]
end MX67
