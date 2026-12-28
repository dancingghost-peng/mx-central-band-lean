import OldLayer19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open Family
variable {level P r X M : ℕ} {D S : Finset ℕ} {Y Z V : ℝ} {p : Test}

/-- The two old coefficients carry the same normalisation. -/
def oldFee (C : ℝ) (S b : ℕ) := C * Real.sqrt ((b:ℝ)/S)

theorem norm_old {b S : ℕ} (hb : 0 < b) (hm : b ∣ M) (hm' : 0 < M)
    (C : ℝ) {c : ℂ}
    (hs : 0 ≤ C) (h : ‖c‖^2 ≤ C^2 * ((b:ℝ)^2/M * ((M:ℝ)/b)^(7/32:ℝ)) / S) :
    ‖c‖ ≤ oldFee C S b := by
  have ht := old_index (show (0:ℝ) < b by exact_mod_cast hb)
    (show (b:ℝ) ≤ M by exact_mod_cast Nat.le_of_dvd hm' hm)
  have h₁ : ‖c‖^2 ≤ C^2*(b:ℝ)/S := h.trans (by gcongr)
  have h₂ : oldFee C S b ^2 = C^2*(b:ℝ)/S := by
    rw [oldFee,mul_pow,Real.sq_sqrt (by positivity)]; ring
  rw [← h₂] at h₁
  have : 0 ≤ oldFee C S b := by unfold oldFee; positivity
  nlinarith

theorem slice_one (S : Finset ℕ) : slice S 1 = S := by simp [slice]

def subbox (B : MX18.Box level P r Y Z D S p) {b a k : ℕ}
    (hb : 0 < b) (hx : 0 < X) (ha : 0 < a) (hk : 0 < k) :
    MX18.Box level P r (Y/a) (Z/(smallB b X:ℝ)/k) (dst D b X k) (slice S a) p := by
  have H := shrink (shrink B (small_pos hb hx).1 ha) hk (show 0 < 1 by decide)
  rw [slice_one,Nat.cast_one,div_one] at H
  exact H

def retainFee (f : NewLevel level) (B : MX18.Box level P r Y Z D S p)
    (V : ℝ) (X b a k : ℕ) :=
  if h : 0 < b ∧ 0 < X ∧ 0 < a ∧ 0 < k then
    f.retainedPrice (subbox B h.1 h.2.1 h.2.2.1 h.2.2.2) (smallX b X/k) V
  else 0

def invoice (level M X : ℕ) (cost : ℕ → ℝ) (fee : ℕ → ℕ → ℕ → ℝ) :=
  ∑ b ∈ M.divisors, ∑ a ∈ M.divisors, cost b * cost a *
    ∑ k ∈ Div level (smallX b X), fee b a k

theorem bill_retained (f : NewLevel level) (B : MX18.Box level P r Y Z D S p)
    (hx : 0 < X) (v : ℕ → ℂ) (a₀ : ℤ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V)
    (c : ℕ → ℕ → ℂ) (cost : ℕ → ℝ)
    (hc : ∀ i ∈ f.I, ∀ b ∈ M.divisors, ‖c i b‖ ≤ cost b)
    (hn : ∀ b ∈ M.divisors, 0 ≤ cost b) :
    (core f).old M X D S v (axisWeight p Y r a₀) c ≤
      invoice level M X cost (retainFee f B V X) := by
  apply ((core f).old_expand hx (fun d h => (B.hd d h).1)
    M S v (axisWeight p Y r a₀) c cost hc hn).trans
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn b hb) (hn a ha))
  apply sum_le_sum
  intro k hk
  have hb' := Nat.pos_of_mem_divisors hb
  have ha' := Nat.pos_of_mem_divisors ha
  have hk' := Nat.pos_of_mem_divisors (mem_filter.mp hk).1
  have hdx := (small_pos hb' hx).2
  have hkv := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
  have hx' := Nat.div_pos (Nat.le_of_dvd hdx hkv) hk'
  rw [retainFee,dif_pos (show 0 < b ∧ 0 < X ∧ 0 < a ∧ 0 < k from ⟨hb',hx,ha',hk'⟩),
      pull_axis p B.pos.1 B.pos.2.2 ha']
  apply f.retained (subbox B hb' hx ha' hk') hx'
  · intro d hd
    exact hv _ (slice_mem (slice_mem hd))
  · intro l hl
    rw [div_div_eq_mul_div,mul_comm (l:ℝ),← Nat.cast_mul]
    exact hV _ (slice_mem hl)
end MX19
