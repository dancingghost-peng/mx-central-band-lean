import Finish52
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

variable {C : Finset Four} {Q : Finset ℕ} {q X y : ℕ}
theorem back (h : Cover C Q) (p : Test) (hp : Smooth h p)
    (X : ℕ) (hq : q ∈ h.qs) (hy : y ∈ units q) :
    high X q y p = ((∑ m ∈ h.ms, if y*m % q = X%q then h.ψ m else 0:ℝ):ℂ)
        - freqTerm p q 0 0 := by
  rw [line_sum h p hp X hq hy]
  let f := freqTerm p q (root X q y)
  let g := fun n : ℤ => if n = 0 then f n else 0
  have hq' := hp.1 q hq
  have hs : Summable f := (progression p
    (show 0 < (q:ℝ) by exact_mod_cast (show 0 < q by omega)) _).1
  have hg : Summable g := summable_of_ne_finset_zero (s:={0}) (by
    intro n hn
    simp at hn
    simp [g,hn])
  have ha : high X q y p = ∑' n, (f n-g n) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0 <;> simp [hn,g,f]
  have he : (∑' n, g n) = freqTerm p q 0 0 := by
    rw [tsum_eq_single 0]
    · simp [g,f,freqTerm]
    · intro n hn; simp [g,hn]
  rw [ha,hs.tsum_sub hg,he]


theorem freq_bound (s : MX48.Scale) (q : ℕ) :
    ‖freqTerm s.test q 0 0‖ ≤ 5*(s.n:ℝ)/q := by
  rw [freqTerm,norm_mul,Circle.norm_coe,mul_one,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _),scaling,norm_mul,Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (g_le _) (Nat.cast_nonneg _)) (by positivity))
  exact le_of_eq (by rw [div_eq_mul_inv];ring)

def unitCost (A : Finset ℕ) (M X q n : ℕ) :=
  (∑ m ∈ A, if n*m % q = X%q then (1:ℝ) else 0) + 5*(M:ℝ)/q

theorem back_le (s : MX48.Scale) (h : Cover C Q) (hp : Smooth h s.test)
    (X : ℕ) (hq : q ∈ h.qs) (hy : y ∈ units q) :
    ‖high X q y s.test‖ ≤ unitCost h.ms s.n X q y := by
  rw [back h s.test hp X hq hy]
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (freq_bound s q)
  rw [Complex.ofReal_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  split
  · rw [←hp.2.1 m]
    exact shape_le s m
  simp
end MX53
