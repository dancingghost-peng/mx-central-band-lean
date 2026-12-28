import Bridge42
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
/-- A common budget for auxiliary divisors, the two incomplete L-factors
and the full height cuts. The constant is chosen before N, t, U and L. -/
theorem References42.uniform (R : References42) (A : Ready42 s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ t : ℝ, ‖recip t‖ ≤ K/2*(1+|t|)) ∧
      (∃ C : ℝ, C ≤ K ∧ ∀ N, Squarefree N → ∀ h,
        (s.basis32 N h).modes.D47 C (ε/19200)) ∧
      ∀ N : ℕ, 0 < N → ∀ t : ℝ,
        (N.divisors.card:ℝ) * ‖euler N (twist (-2*t))‖^2 ≤ K*(N:ℝ)^(ε/19200) := by
  obtain ⟨K,b⟩ := R.budget A he
  refine ⟨K,b.hk,b.zeta,b.sieve,?_⟩
  intro N pos t
  have w := euler_bound pos (z:=twist (-2*t)) (fun p _ => (twist_unit _ _).le)
  have a : (1:ℝ) ≤ N.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr
      (show N.divisors.Nonempty from ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,pos.ne'⟩⟩)
  calc
    _ ≤ (N.divisors.card:ℝ) * (N.divisors.card:ℝ)^2 := by gcongr
    _ = (N.divisors.card:ℝ)^3 := by ring
    _ ≤ (N.divisors.card:ℝ)^5 := pow_le_pow_right₀ a (by decide)
    _ ≤ _ := b.tau N pos

/-- Rotating a complete block before taking a single-column spectral
square introduces no multiplicity. The same U acts on every frequency. -/
theorem rotateSieve42 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : κ → ι → ℂ) (orth : ∀ i j, ∑ k, U k i * star (U k j) = if i=j then 1 else 0)
    (a : ι → ℕ → ℂ) (b : ℕ → ℂ) (J : Finset ℕ) :
    ∑ k, ‖∑ n ∈ J, b n * ∑ i, U k i * a i n‖^2 =
      ∑ i, ‖∑ n ∈ J, b n * a i n‖^2 := by
  let f := fun i => ∑ n ∈ J, b n * a i n
  have h (k : κ) : ∑ n ∈ J, b n * ∑ i, U k i * a i n = ∑ i, U k i * f i := by
    simp only [f,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [h]
  apply Complex.ofReal_injective
  have e (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x * star x := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_sum,e]
  exact rotate42 U orth f f
end Spec
end Estimate
end MX19
