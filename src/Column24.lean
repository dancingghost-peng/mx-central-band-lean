import Shape24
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

open Family
variable {q X a b k : ℕ} {D S : Finset ℕ} {v w : ℕ → ℂ} {C U Y Z : ℝ}

theorem column (D : Finset ℕ) (v : ℕ → ℂ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hc : 0 ≤ C) (q : ℕ) (H : ℝ) (hh : 0 ≤ H) (hd : ∀ d ∈ D, (d:ℝ) ≤ H) :
    lsPrice q C D v ≤ C*(1+H/q) * D.card := by
  have ht : ((D.sup id:ℕ):ℝ) ≤ H := by
    rcases D.eq_empty_or_nonempty with he|he
    · simpa [he] using hh
    obtain ⟨a,ha,h⟩ := exists_mem_eq_sup D he id
    rw [h]; exact hd _ ha
  have h₂ : (∑ d ∈ D, ‖v d‖^2) ≤ D.card := by
    exact (sum_le_sum (g:=fun _ => (1:ℝ)) (fun d h => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hv d h) 2)).trans (by simp)
  unfold lsPrice
  gcongr

theorem scaled_sieve (hc : 0 ≤ C) (hu : 0 ≤ U) (hy : 0 < Y) (_hz : 0 < Z)
    (ha : 0 < a) (q X b k : ℕ)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 2*Z)
    (hs : ∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*Y) :
    Real.sqrt a * lsFee q C U D S v w X b a k ≤
       U*(C*(1+2*max Y Z/q))*base D Y := by
  let H := 2*max Y Z
  have hh : 0 ≤ H := by unfold H; positivity
  have hd' (d : ℕ) (h : d ∈ dst D b X k) : (d:ℝ) ≤ H := by
    have he := hd _ (slice_mem (slice_mem h))
    have ht : d ≤ smallB b X*(k*d) := Nat.le_of_dvd he.1
      ((dvd_mul_left d k).trans (dvd_mul_left _ _))
    exact (show (d:ℝ) ≤ ((smallB b X*(k*d):ℕ):ℝ) by exact_mod_cast ht).trans
      (he.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  have hs' (l : ℕ) (h : l ∈ slice S a) : (l:ℝ) ≤ H := by
    have he := hs _ (slice_mem h)
    have ht := Nat.le_of_dvd he.1 (dvd_mul_left l a)
    exact (show (l:ℝ) ≤ ((a*l:ℕ):ℝ) by exact_mod_cast ht).trans
      (he.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  have h₁ := column _ (lifted v b X k) (fun d h => hv _ (slice_mem (slice_mem h))) hc q H hh hd'
  have h₂ := column _ (pull w a) (fun l h => hw _ (slice_mem h)) hc q H hh hs'
  have h₃ : ((dst D b X k).card:ℝ) ≤ D.card := by exact_mod_cast (slice_card _ _).trans (slice_card _ _)
  let A := C*(1+H/q)
  have hA : 0 ≤ A := by unfold A; positivity
  rw [lsFee,mul_left_comm,base, mul_assoc U]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [← Real.sqrt_mul (by positivity)]
  change _ ≤ A * Real.sqrt _
  rw [← Real.sqrt_sq hA,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h₄ : 0 ≤ lsPrice q C (slice S a) (pull w a) := by unfold lsPrice; positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ h₄ (by positivity)) (by positivity)).trans
  have ht := right_count hy.le ha hs
  change (a:ℝ)*(A*_*(A*_)) ≤ _
  calc
    _ = A^2*(((dst D b X k).card:ℝ)*(a*(slice S a).card:ℝ)) := by unfold dst;ring
    _ ≤ _ := by gcongr

end Estimate
end MX19
