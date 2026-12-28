import RetainJoin19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open Family
variable {level X M : ℕ} {D S : Finset ℕ}

def lsPrice (level : ℕ) (C : ℝ) (D : Finset ℕ) (v : ℕ → ℂ) :=
  C*(1+((D.sup id:ℕ):ℝ)/level) * ∑ d ∈ D, ‖v d‖^2

/-- One-column large sieve (dyadic intervals up to max D combined).
C includes the spectral height and the dyadic logarithm.
The pointwise Hecke cap is required only on divisors of X. -/
structure Sieve (f : Family level) (X : ℕ) (C U : ℝ) : Prop where
  nn : 0 ≤ U
  hecke : ∀ i ∈ f.I, ∀ x ∈ X.divisors, |f.eig i x| ≤ U
  linear : ∀ (A : Finset ℕ) (v : ℕ → ℂ), (∀ d ∈ A, 0 < d) → A.sup id ≤ X →
    ∑ i ∈ f.I, f.w i * ‖col A v (f.eig i)‖^2 ≤ lsPrice level C A v

def lsFee (level : ℕ) (C U : ℝ) (D S : Finset ℕ) (v w : ℕ → ℂ) (X b a k : ℕ) :=
  U * Real.sqrt (lsPrice level C (dst D b X k) (lifted v b X k) *
    lsPrice level C (slice S a) (pull w a))

variable {C U : ℝ} {f : Family level}

theorem sieve_pair (h : Sieve f X C U) {x : ℕ} (hx : x ∈ X.divisors)
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ X) (hs : ∀ l ∈ S, 0 < l ∧ l ≤ X)
    (v w : ℕ → ℂ) :
    f.pair D S x v w ≤ U * Real.sqrt (lsPrice level C D v * lsPrice level C S w) := by
  have hd' := h.linear D v (fun d he => (hd d he).1) (Finset.sup_le fun d he => (hd d he).2)
  have hs' := h.linear S w (fun l he => (hs l he).1) (Finset.sup_le fun l he => (hs l he).2)
  calc
    _ ≤ U * ∑ i ∈ f.I, f.w i * ‖col D v (f.eig i)‖ * ‖col S w (f.eig i)‖ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [norm_mul,mul_comm (f.w i),mul_assoc,mul_assoc (f.w i)]
      exact mul_le_mul_of_nonneg_right (h.hecke i hi x hx)
        (mul_nonneg (f.hw i hi) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ h.nn
      apply Real.le_sqrt_of_sq_le
      simpa using spectral_pair f.I f.w (fun i => ‖col D v (f.eig i)‖)
        (fun i => ‖col S w (f.eig i)‖) (fun _ => 1) f.hw hd'
        (by simpa using hs' : ∑ i ∈ f.I, f.w i * (‖col S w (f.eig i)‖*1)^2 ≤ lsPrice level C S w)

theorem sub_length {A : Finset ℕ} {d e : ℕ}
    (h : ∀ i ∈ A, 0 < i ∧ i ≤ X) (hd : d ∈ slice A e) : 0 < d ∧ d ≤ X := by
  obtain ⟨hp,hu⟩ := h _ (slice_mem hd)
  exact ⟨Nat.pos_of_mul_pos_left hp,(Nat.le_of_dvd hp (dvd_mul_left _ _)).trans hu⟩

theorem bill_missing (h : Sieve f X C U) (hx : 0 < X)
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ X) (hs : ∀ l ∈ S, 0 < l ∧ l ≤ X)
    (v w : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (cost : ℕ → ℝ)
    (hc : ∀ i ∈ f.I, ∀ b ∈ M.divisors, ‖c i b‖ ≤ cost b)
    (hn : ∀ b ∈ M.divisors, 0 ≤ cost b) :
    f.old M X D S v w c ≤ invoice level M X cost (lsFee level C U D S v w X) := by
  apply (f.old_expand hx (fun d h => (hd d h).1) M S v w c cost hc hn).trans
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn _ hb) (hn _ ha))
  apply sum_le_sum
  intro k hk
  have hdx : smallX b X/k ∈ X.divisors := Nat.mem_divisors.mpr
    ⟨(Nat.div_dvd_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hk).1).1).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)),hx.ne'⟩
  exact sieve_pair h hdx (fun _ ht => sub_length (fun _ hu => sub_length hd hu) ht)
    (fun _ ht => sub_length hs ht) _ _

/-- Loss of a prime of P forces the full old index S₀ to contain that
prime in addition to b. No assumption that X is coprime to s. -/
theorem missing_factor {p P b s S₀ d : ℕ} (hp : p.Prime)
    (hq : level * S₀ = s*P) (hl : ¬p ∣ level) (hP : p ∣ P)
    (hc : P.Coprime (X*d)) (hb : b ∣ X*d) (h₀ : b ∣ S₀) (hn : 0 < S₀) :
    b*p ≤ S₀ ∧ b ∣ s := by
  have hcp := hc.of_dvd_right hb
  have hp' : p ∣ level*S₀ := hq ▸ dvd_mul_of_dvd_right hP s
  have hps := (hp.dvd_mul.mp hp').resolve_left hl
  have hb' : b ∣ s*P := hq ▸ dvd_mul_of_dvd_right h₀ level
  exact ⟨Nat.le_of_dvd hn ((hcp.of_dvd_left hP).symm.mul_dvd_of_dvd_of_dvd h₀ hps),
    hcp.symm.dvd_of_dvd_mul_right hb'⟩
end MX19
