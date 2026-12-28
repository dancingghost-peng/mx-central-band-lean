import Gram32
import Cut32
import Mathlib.Data.Nat.Pairing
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
/-- Fourier separation is inherited by a finite linear combination of dilates. -/
theorem dilate_modes32 {h : Bool} {k : ℕ} {ν : ℝ} {F : Field31} {A : ℕ → ℂ}
    (u : Physical31 h k ν F A) (M : ℕ) (c : ℕ → ℂ) :
    Physical31 h k ν (vector31 M.divisors c F) (fun n =>
      ∑ d ∈ M.divisors, c d * (if d ∣ n then (Real.sqrt d:ℂ)*A (n/d) else 0)) where
  periodic y hy := by
    intro x
    unfold vector31 dilate31
    apply sum_congr rfl
    intro d hd
    have := Nat.pos_of_mem_divisors hd
    have t := (u.periodic (d*y) (by positivity)).nat_mul d (d*x)
    rw [mul_add]
    exact congrArg (c d * ·) t
  cont y hy := by
    unfold vector31 dilate31
    apply continuous_finsetSum
    intro d hd
    have := Nat.pos_of_mem_divisors hd
    exact Continuous.const_mul ((u.cont (d*y) (by positivity)).comp
      (show Continuous (fun x : ℝ => d*x) by fun_prop)) _
  positive n hn t ht := by
    rw [project_sum31 u.periodic u.cont (fun _ hd => Nat.pos_of_mem_divisors hd)
      (fun _ _ _ => rfl) hn ht,sum_mul]
    apply sum_congr rfl
    intro d hd
    by_cases h : d ∣ n
    · rw [if_pos h,if_pos h,u.positive _ (Nat.div_pos (Nat.le_of_dvd hn h)
        (Nat.pos_of_mem_divisors hd)) t ht]
      ring
    · simp [h]

def scalar32 (q R M : ℕ) (E : ℕ → ℝ) (d : ℕ) :=
  (Real.sqrt (ratio q R):ℂ) *
      ((∏ p ∈ M.primeFactors, localRow31 (corr31 E p) true (bit32 d p) : ℝ):ℂ)
def copy32 (q R M : ℕ) (E : ℕ → ℝ) (F : Field31) :=
  vector31 M.divisors (scalar32 q R M E) F

theorem trivial32 (q : ℕ) (E : ℕ → ℝ) (F : Field31) :
    copy32 q 1 1 E F = F := by
  have h : vol q ≠ 0 := by linarith [vol_one q]
  funext x y
  simp [copy32,vector31,scalar32,ratio,h,dilate31]

abbrev Seeds32 := ∀ q h, Surface31 q h
def code32 (f q M : ℕ) := Nat.pair f (Nat.pair q M)
def key32 (i : ℕ) := (Nat.unpair i).1
def origin32 (i : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair i).2
@[simp] theorem key_code32 (f q M : ℕ) : key32 (code32 f q M) = f := by
  simp [key32,code32]
@[simp] theorem origin_code32 (f q M : ℕ) : origin32 (code32 f q M) = (q,M) := by
  simp [origin32,code32]
@[simp] theorem recover32 (i : ℕ) :
    code32 (key32 i) (origin32 i).1 (origin32 i).2 = i := by
  simp [code32,origin32,key32]

end Spec

end Estimate
end MX19
