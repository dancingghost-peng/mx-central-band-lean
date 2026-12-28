import Rough48
import Dispersion
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open ArithmeticFunction
variable {H X t : ℕ} {Q : Finset ℕ}
def prime (n : ℕ) : ℝ := if n.Prime then 1 else 0
def unitLoss (q n : ℕ) : ℝ :=
  if n.Prime ∧ ¬n.Coprime q then -(1/(q.totient:ℝ)) else 0
def small (H n : ℕ) := if (n:ℝ) ≤ cut H then prime n else 0
def higher (H n : ℕ) : ℝ :=
  if IsPrimePow n ∧ ¬n.Prime then A (cut H) n / Real.log n else 0
theorem poly_one (H : ℕ) : poly H 1 = 0 := by
  have he : ∀ k : ℕ, (F (cut H)^(k+1)) 1 = 0 := by
    intro k
    rw [pow_succ,mul_apply]
    simp [F]
  unfold poly power
  rw [he 0,he 1,he 2,he 3,he 4,he 5,he 6]
  norm_num
theorem decomposition {n : ℕ} (hn : 0 < n) (hh : n ≤ H) :
    prime n = small H n - higher H n + poly H n := by
  by_cases ho : n = 1
  · subst n; simp [prime,small,higher,poly_one,Nat.not_prime_one]
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hp : poly H n = A (cut H) n / Real.log n :=
    (eq_div_iff hl.ne').mpr ((mul_comm _ _).trans (logarithm (by omega) hh))
  rw [hp,small,higher,prime]
  by_cases h : n.Prime
  · have ha : A (cut H) n = if cut H < n then Real.log n else 0 := by
      change (if rough (cut H) n then vonMangoldt n else 0) = _
      simp [rough,h.primeFactors,vonMangoldt_apply_prime h]
    by_cases he : cut H < n
    · simp [ha,h,he,not_le.mpr he,hl.ne']
    · simp [ha,h,he,le_of_not_gt he]
  by_cases hv : IsPrimePow n
  · simp [h,hv]
  have ha : A (cut H) n = 0 := by
    simp [A,keep,vonMangoldt_apply,hv]
  simp [h,hv,ha]
theorem adjust (X q n : ℕ) :
    primeError X q n = unitLoss q n + prime n * residue X q n := by
  unfold unitLoss primeError prime residue
  by_cases hp : n.Prime <;> by_cases hc : n.Coprime q <;> simp [hp,hc]
  ring
def large (H n : ℕ) (x : ℝ) := if Labels.lower H < n then x else 0
def line (s : Support H) (q n : ℕ) : ℕ → ℝ
  | 0 => unitLoss q n
  | 1 => small H n
  | 2 => -higher H n
  | 3 => poly H n - large H n (poly H n)
  | 4 => large H n (power H 1 n)
  | 5 => large H n (-power H 2 n)
  | 6 => large H n (power H 3 n)
  | 7 => large H n (-power H 4 n - R4 s n)
  | 8 => large H n (power H 5 n)
  | 9 => large H n (-power H 6 n)
  | _ => large H n (power H 7 n)
def atN (s : Support H) (X q n i : ℕ) :=
  line s q n i * (if i = 0 then 1 else residue X q n)
theorem vanished (s : Support H) {n : ℕ} (h : ¬ Labels.lower H < n) : R4 s n = 0 := by
  apply sum_eq_zero
  intro a ha
  have hh := (s.valid a ha).2.2.2.2.1
  have he : Labels.lower H < a.prod := Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast hh)
  exact if_neg (by omega)
theorem atN_sum (s : Support H) (X q : ℕ) {n : ℕ} (hn : 0 < n) (hh : n ≤ H) :
    primeError X q n - modelError (R4 s) X q n =
      ∑ i ∈ range 11, atN s X q n i := by
  rw [adjust,decomposition hn hh]
  change _ - R4 s n * residue X q n = _
  norm_num [sum_range_succ,atN,line]
  by_cases h : Labels.lower H < n
  · simp only [large,if_pos h,poly]; ring
  · simp only [large,if_neg h,vanished s h]; ring
def early (s : Support H) (X t i q : ℕ) :=
  ∑ j ∈ range t, atN s X q (j+1) i
def cost (s : Support H) (X t : ℕ) (Q : Finset ℕ) (i : ℕ) :=
  ∑ q ∈ Q, |early s X t i q|
def debit (s : Support H) (X t : ℕ) (Q : Finset ℕ) :=
  ∑ i ∈ range 11, cost s X t Q i
theorem early_split (s : Support H) (X q : ℕ) (ht : t ≤ H) :
    prefixSum (primeError X q) t - prefixSum (modelError (R4 s) X q) t =
    ∑ i ∈ range 11, early s X t i q := by
  unfold prefixSum pref early
  rw [← sum_sub_distrib,sum_comm (s:=range 11)]
  apply sum_congr rfl
  intro j hj
  exact atN_sum _ _ _ (by omega) ((mem_range.mp hj).trans_le ht)
def removed (s : Support H) {C : ℝ} (ht : t ≤ H)
    (h : debit s X t Q ≤ C * budget H) : Removed s X t Q C :=
  ⟨range 11,early s X t,cost s X t Q,fun q _ => early_split s X q ht,fun _ _ => le_rfl,h⟩
end MX48
