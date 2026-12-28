import Circle31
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


namespace Spec
open Set

open scoped Topology
def vector31 (S : Finset ℕ) (c : ℕ → ℂ) (F : Field31) : Field31 :=
  fun x y => ∑ d ∈ S, c d * dilate31 d F x y

theorem project_sum31 {F G : Field31} {S : Finset ℕ} {c : ℕ → ℂ}
    (hp : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F x y) 1)
    (hc : ∀ y : ℝ, 0 < y → Continuous (fun x => F x y))
    (hd : ∀ d ∈ S, 0 < d) (eq : ∀ x y, 0 < y → G x y = vector31 S c F x y)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    scaled31 G n t =
      ∑ d ∈ S, c d * (if d ∣ n then (Real.sqrt d:ℂ)*scaled31 F (n/d) t else 0) := by
  have hy : 0 < t/n := by positivity
  have e (x : ℝ) : tone31 n x * G x (t/n) =
      ∑ d ∈ S, c d * (tone31 n x * dilate31 d F x (t/n)) := by
    rw [eq _ _ hy,vector31,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have h (d : ℕ) (hd' : d ∈ S) :
      IntervalIntegrable (fun x => c d * (tone31 n x * dilate31 d F x (t/n))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have f := hc (d*(t/n)) (by have := hd d hd';positivity)
    apply Continuous.const_mul
    apply Continuous.mul (by unfold tone31;fun_prop)
    exact f.comp (show Continuous (fun x : ℝ => d*x) by fun_prop)
  rw [scaled31,four31]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum h,mul_sum]
  apply sum_congr rfl
  intro d hd'
  rw [intervalIntegral.integral_const_mul,mul_left_comm,← project31 hp hc (hd d hd') hn ht]
  rfl

structure Physical31 (hol : Bool) (k : ℕ) (ν : ℝ) (F : Field31)
    (A : ℕ → ℂ) : Prop where
  periodic : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F x y) 1
  cont : ∀ y : ℝ, 0 < y → Continuous (fun x => F x y)
  positive : ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
    scaled31 F n t = A n * shape31 hol k ν t

theorem derive31 {hol : Bool} {k : ℕ} {ν : ℝ}
    {F G : Field31} {A B : ℕ → ℂ} {S : Finset ℕ} {c : ℕ → ℂ}
    (f : Physical31 hol k ν F A) (g : Physical31 hol k ν G B)
    (ha : if hol then 2 ≤ k ∧ Even k else -(7/64)^2 ≤ ν)
    (hd : ∀ d ∈ S, 0 < d)
    (eq : ∀ x y, 0 < y → G x y = vector31 S c F x y)
    {n : ℕ} (hn : 0 < n) :
    B n = ∑ d ∈ S, if d ∣ n then c d * (Real.sqrt d:ℂ)*A (n/d) else 0 := by
  obtain ⟨t,ht,he⟩ := shape31_some ha
  apply mul_right_cancel₀ he
  rw [← g.positive _ hn _ ht,project_sum31 f.periodic f.cont hd eq hn ht,sum_mul]
  apply sum_congr rfl
  intro d h
  split
  next hv =>
    rw [f.positive _ (Nat.div_pos (Nat.le_of_dvd hn hv) (hd d h)) _ ht]
    ring
  · ring

end Spec

end Estimate
end MX19
