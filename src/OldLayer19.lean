import OldAxis19
import Retained19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open ArithmeticFunction

structure Family (level : ℕ) where
  I : Finset ℕ
  w : ℕ → ℝ
  eig : ℕ → ℕ → ℝ
  hw : ∀ i ∈ I, 0 ≤ w i
  hf : ∀ i ∈ I, Forward level (eig i)

variable {level X M : ℕ} {D S : Finset ℕ}

def core (f : NewLevel level) : Family level := ⟨f.I,f.w,f.eig,f.hw,f.mul⟩

namespace Family
variable (f : Family level)

def pair (D S : Finset ℕ) (x : ℕ) (v w : ℕ → ℂ) :=
  ∑ i ∈ f.I, f.w i * |f.eig i x| * ‖col D v (f.eig i) * col S w (f.eig i)‖

def oldCol (M X : ℕ) (D : Finset ℕ) (v : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (i : ℕ) :=
  ∑ b ∈ M.divisors, c i b * left D X b v (f.eig i)

def old (M X : ℕ) (D S : Finset ℕ) (v w : ℕ → ℂ) (c : ℕ → ℕ → ℂ) :=
  ∑ i ∈ f.I, f.w i * ‖f.oldCol M X D v c i * f.oldCol M 1 S w c i‖

def dst (D : Finset ℕ) (b X k : ℕ) := slice (slice D (smallB b X)) k
def lifted (v : ℕ → ℂ) (b X k : ℕ) := pull (pull v (smallB b X)) k

theorem left_split {a : ℕ} (hx : 0 < X) (hb : 0 < M) (ha : 0 < a) (hd : ∀ d ∈ D, 0 < d)
    (S : Finset ℕ) (v w : ℕ → ℂ) :
    ∑ i ∈ f.I, f.w i *
      ‖left D X M v (f.eig i) * left S 1 a w (f.eig i)‖ ≤
      ∑ k ∈ Div level (smallX M X), f.pair (dst D M X k) (slice S a)
        (smallX M X/k) (lifted v M X k) (pull w a) := by
  unfold pair
  rw [sum_comm (s:=Div level (smallX M X))]
  apply sum_le_sum
  intro i hi
  rw [left_up (f.hf i hi) hx hb hd,right_down ha,sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (f.hw i hi)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_assoc, norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_assoc (f.w i)]
  apply mul_le_mul_of_nonneg_left _ (f.hw i hi)
  have hk : ‖(moebius k:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n:=k))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hk) (norm_nonneg _)

theorem old_expand (hx : 0 < X) (hd : ∀ d ∈ D, 0 < d)
    (M : ℕ) (S : Finset ℕ) (v w : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (cost : ℕ → ℝ)
    (hc : ∀ i ∈ f.I, ∀ b ∈ M.divisors, ‖c i b‖ ≤ cost b)
    (hn : ∀ b ∈ M.divisors, 0 ≤ cost b) :
    f.old M X D S v w c ≤ ∑ b ∈ M.divisors, ∑ a ∈ M.divisors,
      cost b * cost a * ∑ k ∈ Div level (smallX b X),
        f.pair (dst D b X k) (slice S a) (smallX b X/k) (lifted v b X k) (pull w a) := by
  let z := fun i b a => ‖left D X b v (f.eig i) * left S 1 a w (f.eig i)‖
  calc
    _ ≤ ∑ i ∈ f.I, ∑ b ∈ M.divisors, ∑ a ∈ M.divisors,
         cost b * cost a * (f.w i * z i b a) := by
      apply sum_le_sum
      intro i hi
      unfold oldCol
      rw [sum_mul]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (f.hw i hi)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro b hb
      rw [mul_sum]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (f.hw i hi)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      rw [mul_mul_mul_comm (c i b),norm_mul,norm_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hc i hi b hb) (hc i hi a ha) (norm_nonneg _) (hn _ hb))
        (mul_nonneg (f.hw i hi) (norm_nonneg _))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      rw [sum_comm]
      apply sum_le_sum
      intro a ha
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (f.left_split hx (Nat.pos_of_mem_divisors hb) (Nat.pos_of_mem_divisors ha) hd S v w)
        (mul_nonneg (hn _ hb) (hn _ ha))
end Family
end MX19
