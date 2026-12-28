import Old31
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

/-- An enumeration of a full positive-index spectral expansion at infinity.
Inactive labels pad finite or empty families. "mode" is the common amplitude
after removal of sqrt(y) K or the holomorphic exponential and weight power. -/
structure Modes31 (q : ℕ) (hol : Bool) where
  live : ℕ → Prop
  fresh : ℕ → Prop
  k : ℕ → ℕ
  ν : ℕ → ℝ
  mode : ℕ → ℕ → ℂ
  eig : ℕ → ℕ → ℝ
  odd : ℕ → Bool
  admissible : ∀ i, live i →
    if hol then 2 ≤ k i ∧ Even (k i) else -(7/64)^2 ≤ ν i
  finite : ∀ U : ℝ, {i | live i ∧
    (if hol then (k i:ℝ) ≤ U else ν i ≤ U^2)}.Finite

namespace Modes31
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)

def capSet (U : ℝ) : Finset ℕ := (a.finite U).toFinset
def rho (i n : ℕ) : ℂ :=
  if a.live i then a.mode i n / (Real.sqrt (bkBase hol (a.k i) (a.ν i)):ℂ) else 0
def dr (i n : ℕ) : ℂ :=
  a.mode i n / ((Real.sqrt (drBase hol):ℂ) * (Real.sqrt n:ℂ))

def keep (sg : ℤ) (j : ℕ) (i : ℕ) : Prop :=
  a.live i ∧ a.fresh i ∧ (hol = false ∨ sg = 1) ∧
    j = indexD hol (a.k i) (a.ν i)

theorem cap_mem {i : ℕ} {U : ℝ} :
    i ∈ a.capSet U ↔ a.live i ∧ (if hol then (a.k i:ℝ) ≤ U else a.ν i ≤ U^2) :=
  Set.Finite.mem_toFinset _

theorem in_band {i j : ℕ} (hi : i ∈ a.capSet (4*2^j)) :
    eligible j hol (a.k i) (a.ν i) := by
  obtain ⟨hl,hu⟩ := a.cap_mem.mp hi
  have he := a.admissible i hl
  cases hol
  · exact ⟨he,hu⟩
  · exact ⟨he.1,he.2,hu⟩

theorem cap_of_keep {sg : ℤ} {i j : ℕ} (h : a.keep sg j i) :
    i ∈ a.capSet (4*2^j) := by
  obtain ⟨hl,_,_,rfl⟩ := h
  apply a.cap_mem.mpr
  refine ⟨hl,?_⟩
  cases hol
  · simp only [indexD,if_false,Bool.false_eq_true]
    have ht := shell_hi (Real.sqrt (a.ν i))
    rw [abs_of_nonneg (by positivity)] at ht
    have h0 : 0 ≤ (2:ℝ)^(boxJ (Real.sqrt (a.ν i))) := by positivity
    by_cases hn : 0 ≤ a.ν i
    · exact (Real.sq_sqrt hn).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _)
    · exact (le_of_not_ge hn).trans (sq_nonneg _)
  · simp only [indexD,if_true]
    have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a.k i-1)
    rw [pow_succ] at b
    exact_mod_cast (show a.k i ≤ 4*2^(Nat.log 2 (a.k i-1)) by omega)

def shell (sg : ℤ) (j : ℕ) :=
  (a.capSet (4*2^j)).filter (a.keep sg j)
theorem shell_mem {sg : ℤ} {j i : ℕ} : i ∈ a.shell sg j ↔ a.keep sg j i :=
  mem_filter.trans ⟨And.right,fun e => ⟨a.cap_of_keep e,e⟩⟩

theorem unique_index {sg : ℤ} {i : ℕ} (hi : a.live i) (hf : a.fresh i)
    (on : hol = false ∨ sg = 1) : ∃! j, i ∈ a.shell sg j := by
  exact ⟨_,a.shell_mem.mpr ⟨hi,hf,on,rfl⟩,fun _ h => (a.shell_mem.mp h).2.2.2⟩

theorem empty_hol (a : Modes31 q true) (j : ℕ) : a.shell (-1) j = ∅ := by
  ext i; simp [shell_mem,keep]

end Modes31

end Spec

end Estimate
end MX19
