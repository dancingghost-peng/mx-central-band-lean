import Big76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

variable {α : Type*}
theorem step (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem holder (s : Finset α) (f : α → ℝ) (k : ℕ) :
    (∑ i ∈ s, f i)^(2^k) ≤ (s.card:ℝ)^(2^k-1) * ∑ i ∈ s, f i ^ (2^k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have he : 2^(k+1)-1 = 2*(2^k-1)+1 := by
      rw [pow_succ]
      have := pow_pos (by decide : 0 < (2:ℕ)) k
      omega
    rw [he,pow_succ' 2 k,pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (step s f) _).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (ih (fun i => f i ^ 2)) (by positivity)).trans
    simp only [←pow_mul,←mul_assoc,←pow_add]
    rw [show 2^k+(2^k-1)=2*(2^k-1)+1 by
      have := pow_pos (by decide : 0 < (2:ℕ)) k
      omega]

def bill (S : Finset Four) (X : ℕ) (Q : Finset ℕ) :=
  ∑ x ∈ S, ((reads Q (X-x.prod)).card:ℝ)

theorem reads_nn (S : Finset Four) (X : ℕ) (Q : Finset ℕ) : 0 ≤ bill S X Q :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

end MX76
