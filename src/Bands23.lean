import Sign23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

/-- The shell Test uses the logarithmic convention of Moment18.
The low pass takes values in [0,1] on the entire positive axis. -/
structure Bands23 where
  low : ℝ → ℝ
  band : Test
  small : ∀ x : ℝ, 0 < x → x ≤ 1 → low x = 1
  big : ∀ x : ℝ, 2 ≤ x → low x = 0
  range : ∀ x : ℝ, 0 < x → 0 ≤ low x ∧ low x ≤ 1
  read : ∀ x : ℝ, 0 < x → band.read x = (low x:ℂ) - low (2*x)

namespace Bands23
variable (a : Bands23)

theorem telescope (l : ℕ) (hl : 0 < l) (n : ℕ) :
    (∑ m ∈ Finset.range (n+1), a.band.read (l/(2:ℝ)^m)) = (a.low (l/(2:ℝ)^n):ℂ) := by
  induction n with
  | zero =>
    have h : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    simp [a.read _ (by positivity : (0:ℝ)<l),a.big _ (by linarith : (2:ℝ) ≤ 2*l)]
  | succ n ih =>
    rw [sum_range_succ,ih,a.read _ (by positivity),pow_succ,
      show 2*((l:ℝ)/(2^n*2))=l/(2:ℝ)^n by field_simp]
    ring

theorem support (l : ℕ) (hl : 0 < l) (m : ℕ)
    (ne : a.band.read (l/(2:ℝ)^m) ≠ 0) :
    (2:ℝ)^m/2 < l ∧ (l:ℝ) < 2*2^m := by
  have h : (0:ℝ) < l/(2:ℝ)^m := by positivity
  rw [a.read _ h] at ne
  constructor
  · by_contra! ht
    have hu : (l:ℝ)/2^m ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [a.small _ h (by linarith),a.small _ (by positivity) (by linarith),sub_self] at ne
    exact ne rfl
  · by_contra! ht
    have hu : 2 ≤ (l:ℝ)/2^m := (le_div_iff₀ (by positivity)).mpr ht
    rw [a.big _ hu,a.big _ (by linarith),sub_self] at ne
    exact ne rfl

def mask (n : ℕ) (i : ℤ) : ℂ :=
  if i = 0 then 1 else ∑ m ∈ Finset.range (n+1), a.band.read (i.natAbs/(2:ℝ)^m)

theorem mask_le (n : ℕ) (i : ℤ) :
    ‖1-a.mask n i‖ ≤ 1 ∧ (|(i:ℝ)| ≤ 2^n → a.mask n i = 1) ∧
      (2*2^n ≤ |(i:ℝ)| → a.mask n i = 0) := by
  by_cases hi : i = 0
  · subst i
    simp [mask,show ¬ (2*(2:ℝ)^n ≤ 0) by exact not_le.mpr (by positivity)]
  have he : (i.natAbs:ℝ) = |(i:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [mask,if_neg hi,a.telescope _ (Int.natAbs_pos.mpr hi),he]
  have hh : 0 < |(i:ℝ)|/(2:ℝ)^n := by positivity
  obtain ⟨h₁,h₂⟩ := a.range _ hh
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [a.small _ hh ((div_le_iff₀ (by positivity)).mpr (by simpa using h)),Complex.ofReal_one]
  · rw [a.big _ ((le_div_iff₀ (by positivity)).mpr h),Complex.ofReal_zero]
end Bands23
end MX19
