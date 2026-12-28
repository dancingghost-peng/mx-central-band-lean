import Columns42
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
variable {L U α C : ℝ}

theorem spectralHeight42 (b : 1 ≤ U) (a : -(7/64:ℝ)^2 ≤ ν) :
    ‖order ν‖ ≤ U ↔ ν ≤ U^2 := by
  have up : 0 ≤ U := by linarith
  unfold order
  split
  next hn =>
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
    constructor
    · intro;nlinarith
    · intro;exact ⟨up,by nlinarith⟩
  next hn =>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_le_iff,and_iff_right up]

def range42 (B : Surface31 N h) (U : ℝ) (i : ℕ) : Prop :=
  B.live i ∧ (if h then (B.k i:ℝ) ≤ U else ‖order (B.ν i)‖ ≤ U)

/-- Proposition 4.7 at infinity with trivial multiplier. The finite list may
be any exact enumeration of the height cut. -/
def Dr42 {B : Surface31 N h} (a : Columns42 B) (C α : ℝ) : Prop :=
  ∀ U L : ℝ, 1 ≤ U → 1/2 ≤ L →
    ∀ I J : Finset ℕ, (∀ i, i ∈ I ↔ range42 B U i) →
      (∀ n, n ∈ J ↔ L < n ∧ (n:ℝ) ≤ 2*L) → ∀ b : ℕ → ℂ,
    ∑ i ∈ I, drWeight h (B.k i) (B.ν i) *
      ‖∑ n ∈ J, b n * (Real.sqrt n:ℂ) * a.dr i n‖^2 ≤
    C * (U^2 + (Real.sqrt 1)*(↑(Nat.gcd N (N/N))/(N:ℝ))*L^(1+α)) * ∑ n ∈ J, ‖b n‖^2

namespace Columns42
variable {B : Surface31 N h}
theorem height (b : 1 ≤ U) (i : ℕ) : i ∈ B.modes.capSet U ↔ range42 B U i := by
  rw [Modes31.cap_mem,range42]
  cases h
  · change (B.live i ∧ B.ν i ≤ U^2) ↔ B.live i ∧ ‖order (B.ν i)‖ ≤ U
    exact and_congr_right fun hi => (spectralHeight42 b (B.admissible i hi)).symm
  rfl

theorem column (a : Columns42 B) (hi : B.live i) (l : 1/2 ≤ L) (b : ℕ → ℂ) :
    ‖∑ n ∈ window31 L, b n * (Real.sqrt n:ℂ) * a.dr i n‖ =
    ‖∑ n ∈ window31 L, b n * (Real.sqrt n:ℂ) * B.modes.dr i n‖ := by
  conv_rhs => rw [← one_mul (‖_‖:ℝ),← a.uv i,← norm_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have z : 0 < (n:ℝ) := lt_trans (by linarith) ((window31_mem l).mp hn).1
  rw [a.readDr hi (by exact_mod_cast z),mul_left_comm]

theorem sieve (a : Columns42 B) (sf : Squarefree N) (d : Dr42 a C α) :
    B.modes.D47 C α := by
  intro U L u l b
  have e := d U L u l _ _ (height u) (fun _ => window31_mem l) b
  have hn : 0 < N := Nat.pos_of_ne_zero sf.ne_zero
  rw [Nat.div_self hn,(Nat.coprime_one_right N).gcd_eq_one,Nat.cast_one,Real.sqrt_one,one_mul,one_div,inv_mul_eq_div] at e
  refine le_trans (le_of_eq ?_) e
  refine sum_congr rfl fun i hi => ?_
  rw [column a (B:=B) ((height (B:=B) u i).mp hi).1 l]
  rfl
end Columns42
end Spec
end Estimate
end MX19
