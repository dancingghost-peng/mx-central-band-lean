import Lift32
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
variable {q R M L : ℕ}
def index32 (n : ℕ) : ℝ := n*vol n

theorem mass32 (hq : 0<q) (hr : 0<R) :
    0 < ratio q R ∧ (Real.sqrt (ratio q R))^2 * (index32 (q*R)/index32 q) = 1 := by
  have h := vol_one q
  have h' := vol_one (q*R)
  have hp : 0 < ratio q R := by unfold ratio;positivity
  refine ⟨hp,?_⟩
  rw [Real.sq_sqrt hp.le,ratio,index32,index32,Nat.cast_mul]
  field_simp

def bigRow32 (q R M : ℕ) (E : ℕ → ℝ) (d : ℕ) :=
  (↑(Real.sqrt (ratio q R) * row32 (corr31 E) R M d):ℂ)

theorem spread32 (sf : Squarefree R) (hm : M ∣ R) (E : ℕ → ℝ) (F : Field31) :
    copy32 q R M E F = vector31 R.divisors (bigRow32 q R M E) F := by
  have sub : M.divisors ⊆ R.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans hm,sf.ne_zero⟩
  funext x y
  rw [copy32,vector31,vector31,← sum_subset sub (f:=fun d => bigRow32 q R M E d * dilate31 d F x y)
    (by intro d hd h;simp [bigRow32,restrict_row32 sf hm _ hd,h])]
  apply sum_congr rfl
  intro d hd
  simp only [bigRow32,restrict_row32 sf hm _ (sub hd),if_pos hd,scalar32,Complex.ofReal_mul]

abbrev Domain32 := ℝ × ℝ
def integrand32 (F G : Field31) (z : Domain32) :=
    F z.1 z.2 * star (G z.1 z.2)
def pet32 (μ : Measure Domain32) (F G : Field31) :=
    ∫ z, integrand32 F G z ∂μ

theorem linear32 {μ : Measure Domain32} {F G : Field31} {S U : Finset ℕ}
    (a b : ℕ → ℂ)
    (int : ∀ d ∈ S, ∀ e ∈ U, Integrable (integrand32 (dilate31 d F) (dilate31 e G)) μ) :
    pet32 μ (vector31 S a F) (vector31 U b G) =
    ∑ d ∈ S, ∑ e ∈ U, a d * star (b e) * pet32 μ (dilate31 d F) (dilate31 e G) := by
  let g := fun d e z => a d * star (b e) * integrand32 (dilate31 d F) (dilate31 e G) z
  have i (d) (hd : d ∈ S) (e) (he : e ∈ U) : Integrable (g d e) μ :=
    (int d hd e he).const_mul _
  have hi (d) (hd : d ∈ S) : Integrable (fun z => ∑ e ∈ U, g d e z) μ :=
    integrable_finsetSum _ (i d hd)
  have eq (z) : integrand32 (vector31 S a F) (vector31 U b G) z =
      ∑ d ∈ S, ∑ e ∈ U, g d e z := by
    unfold integrand32 vector31
    rw [star_sum,sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    unfold g integrand32
    rw [star_mul']
    ring
  unfold pet32
  simp_rw [eq]
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro d hd
  rw [integral_finsetSum _ (i d hd)]
  apply sum_congr rfl
  intro e he
  exact integral_const_mul _ _
end Spec

end Estimate
end MX19
