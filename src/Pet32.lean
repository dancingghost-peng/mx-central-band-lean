import Mass32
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
variable {q R M L : ℕ} {E : ℕ → ℝ} {μ : Measure Domain32} {F G : Field31}
/-- Unorthogonalized Petersson matrix in the unscaled hyperbolic measure. -/
structure Raw32 (μ : Measure Domain32) (q R : ℕ) (E : ℕ → ℝ) (F : Field31) : Prop where
  int : ∀ d ∈ R.divisors, ∀ e ∈ R.divisors,
    Integrable (integrand32 (dilate31 d F) (dilate31 e F)) μ
  entry : ∀ d ∈ R.divisors, ∀ e ∈ R.divisors,
    pet32 μ (dilate31 d F) (dilate31 e F) =
      ((index32 (q*R)/index32 q * gram32 (corr31 E) R d e : ℝ):ℂ)

theorem pet_ortho32 (hq : 0 < q) (sf : Squarefree R) (h : Good31 R E)
    (base : Raw32 μ q R E F) (hm : M ∣ R) (hl : L ∣ R) :
    pet32 μ (copy32 q R M E F) (copy32 q R L E F) = if M=L then 1 else 0 := by
  rw [spread32 sf hm,spread32 sf hl,linear32 _ _ base.int]
  have scale := (mass32 hq (Nat.pos_of_ne_zero sf.ne_zero)).2
  have e := congrArg Complex.ofReal (matrix32 sf h hm hl)
  simp only [Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] at e
  apply Eq.trans _ e
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  rw [base.entry d hd f hf,bigRow32,bigRow32,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  linear_combination (row32 (corr31 E) R M d * row32 (corr31 E) R L f *
    gram32 (corr31 E) R d f) * scale

structure Separate32 (μ : Measure Domain32) (R S : ℕ) (F G : Field31) : Prop where
  int : ∀ d ∈ R.divisors, ∀ e ∈ S.divisors, Integrable (integrand32 (dilate31 d F) (dilate31 e G)) μ
  entry : ∀ d ∈ R.divisors, ∀ e ∈ S.divisors, pet32 μ (dilate31 d F) (dilate31 e G) = 0

theorem distinct32 {q' S : ℕ} {E' : ℕ → ℝ} (sr : Squarefree R) (ss : Squarefree S)
    (hm : M ∣ R) (hl : L ∣ S) (base : Separate32 μ R S F G) :
    pet32 μ (copy32 q R M E F) (copy32 q' S L E' G) = 0 := by
  rw [spread32 sr hm,spread32 ss hl,linear32 _ _ base.int]
  exact sum_eq_zero (fun d hd => sum_eq_zero (fun e he => by rw [base.entry d hd e he,mul_zero]))

theorem units32 (hq : 0 < q) (sf : Squarefree R) (h : Good31 R E) (hm : M ∣ R) :
    scalar32 q R M E M ≠ 0 := by
  have g : Good31 M E := fun p hp => h p (Nat.primeFactors_mono hm sf.ne_zero hp)
  have v : 0 < ∏ p ∈ M.primeFactors, localRow31 (corr31 E p) true (bit32 M p) := by
    apply prod_pos
    intro p hp
    simpa [localRow31,bit32,Nat.dvd_of_mem_primeFactors hp] using
      (normal31_bound (gap31 g hp).1).2.1
  have ht := (mass32 hq (Nat.pos_of_ne_zero sf.ne_zero)).1
  unfold scalar32
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
    (Complex.ofReal_ne_zero.mpr v.ne')

/-- Triangular change of coordinates, valid for any complex linear functional. -/
theorem total32 (hq : 0 < q) (sf : Squarefree R) (h : Good31 R E)
    (v : ℕ → ℂ) (zero : ∀ M, M ∣ R → ∑ d ∈ M.divisors, scalar32 q R M E d * v d = 0)
    (M : ℕ) (hm : M ∣ R) : v M = 0 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    have hp := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero sf.ne_zero)
    have d := zero M hm
    rw [sum_eq_single_of_mem M (Nat.mem_divisors.mpr ⟨dvd_refl _,hp.ne'⟩)] at d
    · exact (mul_eq_zero.mp d).resolve_left (units32 hq sf h hm)
    · intro a ha ne
      have hd := Nat.dvd_of_mem_divisors ha
      rw [ih a (lt_of_le_of_ne (Nat.le_of_dvd hp hd) ne) (hd.trans hm),mul_zero]
end Spec

end Estimate
end MX19
