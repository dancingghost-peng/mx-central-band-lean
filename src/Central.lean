import Summation
noncomputable section
open Finset Filter
open scoped Topology
namespace MX
set_option autoImplicit false
set_option maxHeartbeats 1400000

def logScale (H : ℕ) := Real.log (2*(H:ℝ))
def saving (H : ℕ) := logScale H ^ (1/10:ℝ)
def budget (H : ℕ) : ℝ := H / ((logScale H)^2 * saving H)

def primeError (X q n : ℕ) : ℝ :=
  if n.Prime then
    (if n % q = X % q then (1:ℝ) else 0) - 1/(Nat.totient q:ℝ)
  else 0

def modelError (R : ℕ → ℝ) (X q n : ℕ) : ℝ :=
  R n * ((if n % q = X % q then (1:ℝ) else 0) -
    if n.Coprime q then 1/(Nat.totient q:ℝ) else 0)

def prefixSum (x : ℕ → ℝ) (n : ℕ) := pref (fun i => x (i+1)) n
def window (H : ℕ) (x : ℕ → ℝ) (i : ℕ) := x (H/3+i+1)

theorem split_window (x : ℕ → ℝ) (H n : ℕ) :
    pref (window H x) n = prefixSum x (H/3+n) - prefixSum x (H/3) := by
  unfold prefixSum pref window
  rw [sum_range_add, add_sub_cancel_left]

def fLog (H i : ℕ) := Real.log ((H/3+i+1:ℕ):ℝ)
def gLog (H X i : ℕ) := Real.log ((X-(H/3+i+1):ℕ):ℝ)
def weight (H X i : ℕ) := fLog H i * gLog H X i

/-- Finite Stieltjes reading, retaining the original modulus coefficient. -/
def central (H X : ℕ) (Q : Finset ℕ) (w : ℕ → ℝ) (S : ℝ) : ℝ :=
  (∑ q ∈ Q, w q * ∑ i ∈ range (H/2-H/3),
    weight H X i * window H (primeError X q) i) / (2*S*((H:ℝ)/6))

def coeff (cut : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad] (q : ℕ) :=
  if bad q then (ArithmeticFunction.moebius q : ℝ) * cut q else 0

theorem coeff_bound (cut : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad]
    (h : ∀ q, |cut q| ≤ 1) (q : ℕ) : |coeff cut bad q| ≤ 1 := by
  unfold coeff
  split
  · rw [abs_mul, ← Int.cast_abs]
    have hb : ((|ArithmeticFunction.moebius q|:ℤ):ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (h q)
  · norm_num

theorem log_var {H X : ℕ} (hH : 6 ≤ H) (hx : H ≤ X) (hx' : X < 2*H) :
    let n := H/2-H/3
    |weight H X (n-1)| + ∑ i ∈ range (n-1), |weight H X (i+1) - weight H X i| ≤
      3*(logScale H)^2 := by
  have hb : ∀ v : ℕ, 1 ≤ v → v ≤ 2*H →
      0 ≤ Real.log (v:ℝ) ∧ Real.log (v:ℝ) ≤ logScale H := by
    intro v h₁ h₂
    have hv : 1 ≤ (v:ℝ) := by exact_mod_cast h₁
    exact ⟨Real.log_nonneg hv,Real.log_le_log (by linarith) (by exact_mod_cast h₂)⟩
  apply product_variation (fLog H) (gLog H X)
  · intro i hi; apply hb <;> omega
  · intro i hi; apply hb <;> omega
  · intro i hi
    apply Real.log_le_log <;> exact_mod_cast (by omega)
  · intro i hi
    apply Real.log_le_log <;> exact_mod_cast (by omega)

/-- The two analytic estimates in manuscript 16, on the SAME row and endpoint.
The model R is a function of the integer, not of q or the prefix endpoint. -/
structure Estimates (H X : ℕ) (Q : Finset ℕ) (R : ℕ → ℝ) (C : ℝ) : Prop where
  P : ∀ t, H/3 ≤ t → t ≤ H/2 →
    ∑ q ∈ Q, |prefixSum (primeError X q) t - prefixSum (modelError R X q) t| ≤ C*budget H
  U3 : ∀ t, H/3 ≤ t → t ≤ H/2 →
    ∑ q ∈ Q, |prefixSum (modelError R X q) t| ≤ C*budget H

theorem prefix_gap {H X : ℕ} {Q : Finset ℕ} {R w : ℕ → ℝ} {C : ℝ}
    (h : Estimates H X Q R C) (hw : ∀ q ∈ Q, |w q| ≤ 1) {i : ℕ}
    (hi : i ≤ H/2-H/3) :
    |pref (fun j => ∑ q ∈ Q, w q * window H (primeError X q) j) i| ≤ 4*C*budget H := by
  let d := fun q t => prefixSum (primeError X q) t - prefixSum (modelError R X q) t
  let m := fun q t => prefixSum (modelError R X q) t
  have bound (v : ℕ → ℕ → ℝ) (hv : ∀ t, H/3 ≤ t → t ≤ H/2 →
      ∑ q ∈ Q, |v q t| ≤ C*budget H) :
      ∑ q ∈ Q, |v q (H/3+i) - v q (H/3)| ≤ C*budget H + C*budget H := by
    refine (sum_le_sum fun q _ => abs_sub (v q (H/3+i)) (v q (H/3))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hv _ (by omega) (by omega)) (hv _ le_rfl (by omega))
  refine (aggregate_bound Q w (fun q => window H (primeError X q))
    (fun q => window H (modelError R X q)) hw
    (U:= C*budget H + C*budget H) (V:= C*budget H + C*budget H) ?_ ?_).trans (by linarith)
  · refine le_trans ?_ (bound d h.P)
    apply sum_le_sum
    intro q _
    rw [split_window, split_window]
    unfold d
    exact le_of_eq (congrArg abs (by ring))
  · simpa only [split_window, m] using bound m h.U3

theorem central_bound {H X : ℕ} {Q : Finset ℕ} {R w : ℕ → ℝ} {C S s : ℝ}
    (hH : 6 ≤ H) (hx : H ≤ X) (hx' : X < 2*H) (hs : 0 < s) (hS : s ≤ S)
    (hc : 0 ≤ C) (h : Estimates H X Q R C) (hw : ∀ q ∈ Q, |w q| ≤ 1) :
    |central H X Q w S| ≤ (36*C/s)/saving H := by
  have hpos : 6 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp : 0 < (H:ℝ) := by linarith
  have hl : 0 < logScale H := Real.log_pos (by linarith)
  have hu : 0 < saving H := Real.rpow_pos_of_pos hl _
  have hs' := hs.trans_le hS
  unfold central
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*S*((H:ℝ)/6))]
  apply (div_le_iff₀ (by positivity)).mpr
  simp_rw [mul_sum]
  rw [sum_comm]
  have eq : ∀ i q, w q * (weight H X i * window H (primeError X q) i) =
      weight H X i * (w q * window H (primeError X q) i) := fun _ _ => mul_left_comm _ _ _
  simp_rw [eq, ← mul_sum]
  refine (abel_bound _ _ (fun _ hk => prefix_gap h hw hk) (log_var hH hx hx')).trans ?_
  unfold budget
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hS hc]
end MX
