import Free88
import Squares76
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

def fee (H : ℕ) := (H:ℝ) / logScale H ^ 6
def cost (k : ℕ) : ℝ := 2*2^(2^k:ℕ)

theorem harm (N k : ℕ) :
    (∑ n ∈ Icc 1 N, tau n ^ k / n) ≤ (1 + log N)^(2^k:ℕ) := by
  induction k with
  | zero =>
    have h := harmonic_le_one_add_log N
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    simpa only [pow_zero,pow_one,one_div] using h
  | succ k h =>
    have pos (n : ℕ) := pow_nonneg (tn n) k
    have s := moment_step N (fun n => tau n^k) (fun n => tau n^k) pos pos
      (fun a b ha hb => by rw [←mul_pow];exact pow_le_pow_left₀ (tn _) (submult ha hb) k)
    simp only [pow_succ' (tau _) k] 
    rw [pow_succ (2:ℕ),pow_mul]
    exact s.trans (pow_le_pow_left₀
      (sum_nonneg fun n _ => div_nonneg (pos n) (by positivity)) h 2)

theorem onSet (a : Room H) (hs : S ⊆ Icc 1 (2*H)) (k : ℕ) :
    (∑ n ∈ S, tau n^k) ≤ cost k * H * logScale H^(2^k:ℕ) := by
  have hh := a.big
  have hp := a.pos
  have aux : 0 < ((2*H:ℕ):ℝ) := by positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*H), tau n^k :=
      sum_le_sum_of_subset_of_nonneg hs fun n _ _ => pow_nonneg (tn n) _
    _ ≤ ((2*H:ℕ):ℝ) * ∑ n ∈ Icc 1 (2*H), tau n^k / n := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      have h₁ := (mem_Icc.mp hn).1
      rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hn).2) (pow_nonneg (tn _) _)
    _ ≤ ((2*H:ℕ):ℝ) * (1+log ((2*H:ℕ):ℝ))^(2^k:ℕ) :=
      mul_le_mul_of_nonneg_left (harm _ _) aux.le
    _ ≤ _ := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      change 2*(H:ℝ) * (1+logScale H)^(2^k:ℕ) ≤ _
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+logScale H)
        (by linarith [a.oneL] : 1+logScale H ≤ 2*logScale H) (2^k:ℕ)
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2*H)).trans ?_
      unfold cost
      rw [mul_pow]; exact le_of_eq (by ring)

def price (H X n : ℕ) := tau (X-n) + 4 * logScale H ^ 2

theorem weights (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (hs : S ⊆ Icc 1 (H/2))
    (k : ℕ) (hk : k=2 ∨ k=4) :
    (∑ n ∈ S, price H X n ^ k) ≤
      (2^k * (cost k + 4^k)) * H * logScale H^(2^k:ℕ) := by
  have aux (n : ℕ) (hn : n ∈ S) := mem_Icc.mp (hs hn)
  have hi : Set.InjOn (fun n : ℕ => X-n) ↑S := by
    intro m hm n hn e
    have := aux _ hm
    have := aux _ hn
    dsimp at e; omega
  have sub : S.image (fun n => X-n) ⊆ Icc 1 (2*H) := by
    intro u h;obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    have := aux _ hn; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc : (S.card:ℝ) ≤ H := by
    apply Nat.cast_le.mpr
    exact (card_le_card hs).trans (by simp [Nat.card_Icc];omega)
  have hp := a.pos
  have full := onSet a sub k
  rw [sum_image hi] at full
  have e : 2*k ≤ 2^k := by rcases hk with rfl|rfl <;> decide
  have h := pow_le_pow_right₀ a.oneL e
  calc
    _ ≤ ∑ n ∈ S, 2^k * (tau (X-n)^k + (4 * logScale H^2)^k) := by
      apply sum_le_sum
      intro n _
      have hn := tn (X-n)
      unfold price
      rcases le_total (tau (X-n)) (4*logScale H^2) with u|u
      · refine (pow_le_pow_left₀ (by positivity) (show tau (X-n)+4*logScale H^2 ≤ 2*(4*logScale H^2) by linarith) k).trans ?_
        rw [mul_pow];gcongr;exact le_add_of_nonneg_left (by positivity)
      · refine (pow_le_pow_left₀ (by positivity) (show tau (X-n)+4*logScale H^2 ≤ 2*tau (X-n) by linarith) k).trans ?_
        rw [mul_pow];gcongr;exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_pow,←pow_mul]
      apply le_trans (mul_le_mul_of_nonneg_left
        (add_le_add full (mul_le_mul hc (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤4^k))
          (by positivity) (by positivity))) (by positivity : (0:ℝ) ≤ 2^k))
      exact le_of_eq (by ring)
end MX89
