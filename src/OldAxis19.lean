import Inversion19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open ArithmeticFunction
def left (D : Finset ℕ) (X b : ℕ) (v : ℕ → ℂ) (L : ℕ → ℝ) :=
  ∑ d ∈ D, if b ∣ X*d then v d * L (X*d/b) else 0

def smallB (b X : ℕ) := b / b.gcd X
def smallX (b X : ℕ) := X / b.gcd X

theorem cancel_old {b : ℕ} (hb : 0 < b) (X d : ℕ) :
    (b ∣ X*d ↔ smallB b X ∣ d) ∧ X*d/b = smallX b X*d / smallB b X := by
  let g := b.gcd X
  have hg := Nat.gcd_pos_of_pos_left X hb
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have e₁ : g * smallB b X = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have e₂ : g * (smallX b X*d) = X*d := by
    rw [← mul_assoc,show g * smallX b X = X from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  constructor
  · calc
      _ ↔ g * smallB b X ∣ g * (smallX b X*d) := by rw [e₁,e₂]
      _ ↔ _ := (Nat.mul_dvd_mul_iff_left hg).trans hc.dvd_mul_left
  · have hh := Nat.mul_div_mul_left (smallX b X*d) (smallB b X) (show 0 < g from hg)
    rwa [e₁,e₂] at hh

theorem small_pos {b X : ℕ} (hb : 0 < b) (hx : 0 < X) :
    0 < smallB b X ∧ 0 < smallX b X :=
  ⟨Nat.div_pos (Nat.gcd_le_left _ hb) (Nat.gcd_pos_of_pos_left X hb),
   Nat.div_pos (Nat.gcd_le_right _ hx) (Nat.gcd_pos_of_pos_left X hb)⟩

theorem left_down {b X : ℕ} (hb : 0 < b) (hx : 0 < X)
    (D : Finset ℕ) (v : ℕ → ℂ) (L : ℕ → ℝ) :
    left D X b v L =
      ∑ d ∈ slice D (smallB b X), pull v (smallB b X) d * L (smallX b X*d) := by
  rw [left,slice_sum _ (small_pos hb hx).1]
  apply sum_congr rfl
  intro d _
  simp only [(cancel_old hb X d).1]
  split
  · next h =>
    rw [(cancel_old hb X d).2,Nat.mul_div_assoc _ h,pull,Nat.mul_div_cancel' h]
  · rfl

theorem mob_axis {level X : ℕ} {L : ℕ → ℝ} {D : Finset ℕ}
    (h : Forward level L) (hx : 0 < X) (hd : ∀ d ∈ D, 0 < d) (v : ℕ → ℂ) :
    ∑ d ∈ D, v d * L (X*d) =
      ∑ k ∈ Div level X, (moebius k:ℂ) * (L (X/k):ℂ) * col (slice D k) (pull v k) L := by
  rw [sum_congr rfl (g:=fun d => v d * ∑ k ∈ Div level X, if k ∣ d then
    (moebius k:ℂ) * ((L (X/k):ℂ)*L (d/k)) else 0)
    (fun d hd' => by rw [inverse h hx (hd d hd')])]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hp := Nat.pos_of_mem_divisors (mem_filter.mp hk).1
  rw [col,slice_sum _ hp,mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases hkd : k ∣ d
  · rw [if_pos hkd,if_pos hkd,pull,Nat.mul_div_cancel' hkd]; ring
  · rw [if_neg hkd,if_neg hkd]; ring

theorem right_down {a : ℕ} (ha : 0 < a) (S : Finset ℕ) (w : ℕ → ℂ) (L : ℕ → ℝ) :
    left S 1 a w L = col (slice S a) (pull w a) L := by
  rw [col,slice_sum _ ha,left]
  apply sum_congr rfl
  intro l _
  rw [one_mul]
  split
  · next h => rw [pull,Nat.mul_div_cancel' h]
  · rfl

theorem left_up {level X b : ℕ} {L : ℕ → ℝ} {D : Finset ℕ}
    (h : Forward level L) (hx : 0 < X) (hb : 0 < b) (hd : ∀ d ∈ D, 0 < d) (v : ℕ → ℂ) :
    left D X b v L = ∑ k ∈ Div level (smallX b X),
      (moebius k:ℂ) * (L (smallX b X/k):ℂ) *
      col (slice (slice D (smallB b X)) k) (pull (pull v (smallB b X)) k) L := by
  rw [left_down hb hx,mob_axis h (small_pos hb hx).2 (fun _ h' => slice_pos hd h')]
end MX19
