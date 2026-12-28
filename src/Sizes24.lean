import Axis23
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

variable {D S : Finset ℕ} {a b k X q M : ℕ} {Y : ℝ}

theorem slice_card (D : Finset ℕ) (a : ℕ) : (slice D a).card ≤ D.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem right_count (hy : 0 ≤ Y) (ha : 0 < a) (hs : ∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*Y) :
    (a:ℝ)*(slice S a).card ≤ 2*Y := by
  have hu : (slice S a).card * a ≤ ⌊2*Y⌋₊ := by
      have hm := multiples (S:=S.filter (fun l => a ∣ l)) (M:=⌊2*Y⌋₊) ha
        (fun l hl => ⟨(hs l (mem_filter.mp hl).1).1,
          Nat.le_floor (hs l (mem_filter.mp hl).1).2,(mem_filter.mp hl).2⟩)
      exact (Nat.mul_le_mul_right a card_image_le).trans hm
  rw [mul_comm]
  exact (show ((slice S a).card:ℝ)*a ≤ ⌊2*Y⌋₊ by exact_mod_cast hu).trans (Nat.floor_le (by positivity))


theorem divX (b X : ℕ) : smallX b X ∣ X :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
theorem x_piece (hb : 0 < b) (hx : 0 < X) (hk : k ∈ Div q (smallX b X)) :
    0 < smallX b X/k ∧ smallX b X/k ∣ X := by
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
  exact ⟨Nat.div_pos (Nat.le_of_dvd (small_pos hb hx).2 hd)
    (Nat.pos_of_mem_divisors (mem_filter.mp hk).1),(Nat.div_dvd_of_dvd hd).trans (divX b X)⟩

def nOld (M X : ℕ) : ℝ := (M.divisors.card:ℝ)^2 * X.divisors.card

theorem invoice_le {cost : ℕ → ℝ} {fee : ℕ → ℕ → ℕ → ℝ} {V : ℝ} (hx : 0 < X)
    (hv : 0 ≤ V)
    (h : ∀ b ∈ M.divisors, ∀ a ∈ M.divisors, ∀ k ∈ Div q (smallX b X),
      cost b * cost a * fee b a k ≤ V) :
    invoice q M X cost fee ≤ nOld M X * V := by
  have hk (b : ℕ) : (Div q (smallX b X)).card ≤ X.divisors.card :=
    (card_le_card (filter_subset _ _)).trans (divisors_le (divX b X) hx)
  calc
    _ ≤ ∑ _b ∈ M.divisors, ∑ _a ∈ M.divisors, (X.divisors.card:ℝ)*V := by
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro a ha
      rw [mul_sum]
      apply (sum_le_sum (h b hb a ha)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk b) hv
    _ = _ := by simp only [sum_const,nsmul_eq_mul,nOld];ring

theorem old_pair {S₀ : ℕ} (h : 0 < S₀) (C : ℝ) (b a : ℕ) :
    oldFee C S₀ b * oldFee C S₀ a = C^2 * Real.sqrt b / S₀ * Real.sqrt a := by
  rw [oldFee,oldFee,Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)]
  have he := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) S₀)
  field_simp
  nlinarith [congrArg (fun z => C^2*Real.sqrt b*Real.sqrt a*z) he]

end Estimate
end MX19
