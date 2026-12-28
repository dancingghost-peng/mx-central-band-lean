import Germ47
import Shift47
import Identity47
import Inertia47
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open scoped ComplexConjugate
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


/-- Common Euler data. Neither continuation is defined using the other. -/
structure FL47 (Z : Nat.Primes → Fin m → ℂ) (χ : Char45 q) where
  F : ℂ → ℂ
  entire : Differentiable ℂ F
  order : finite47 F
  R : ℝ
  right : ∀ z : ℂ, R < z.re → F z = reg47 z * ∏' p, prime47 Z χ z p

structure BB47 (d : ℕ) (Z : Nat.Primes → Fin m → ℂ) (η : Char45 q)
    (gamma : ℂ → ℂ) where
  B : ℂ → ℂ
  D : ℂ → ℂ
  mero : Meromorphic B
  /-- Only the two possible poles of the normalized partial function. -/
  obstruct : ∀ z : ℂ, z = 0 ∨ z = 1 → ¬ContinuousAt B z → shares47 d η
  dual : DifferentiableOn ℂ D right47
  R : ℝ
  right : ∀ z : ℂ, R < z.re → HasProd (prime47 Z (η^2) z) (B z)
  other : ∀ z : ℂ, R < z.re → HasProd (prime47 (dualRoots47 Z) (η^2)⁻¹ z) (D z)
  equation : ∀ z : ℂ, z.re < 0 →
    ∀ᶠ t in 𝓝[≠] z, B t = gamma t * D (1-t)

variable {Z : Nat.Primes → Fin m → ℂ} {d : ℕ} {η : Char45 q} {γ : ℂ → ℂ}
variable (B₁ : BB47 d Z η γ) (F : FL47 Z (η^2))

theorem common47 (z : ℂ) (h : max B₁.R F.R < z.re) :
    F.F z = reg47 z * B₁.B z := by
  rw [F.right z (lt_of_le_of_lt (le_max_right _ _) h),
    (B₁.right z (lt_of_le_of_lt (le_max_left _ _) h)).tprod_eq]

include B₁ in
theorem endpoints47 (hs : (η^2).IsPrimitive) (z : ℂ) (hz : z = 0 ∨ z = 1) :
    F.F z = 0 := by
  have t : ContinuousAt B₁.B z := by
    by_contra e
    exact inertia47 d η hs (B₁.obstruct z hz e)
  rw [atRegular47 F.entire B₁.mero _ (common47 B₁ F) z t]
  rcases hz with rfl|rfl <;> simp [reg47]

include B₁ in
theorem regularized47 (hs : (η^2).IsPrimitive) (z : ℂ) :
    F.F z = reg47 z * lift47 F.F z :=
  fill47 (endpoints47 B₁ F hs 0 (.inl rfl)) (endpoints47 B₁ F hs 1 (.inr rfl)) z

theorem off47 (z : ℂ) (h : z.re < 0 ∨ 1 < z.re) : reg47 z ≠ 0 := by
  simp only [reg47,ne_eq,mul_eq_zero,sub_eq_zero]
  rintro (rfl|rfl) <;> norm_num at h

theorem germ47 (hs : (η^2).IsPrimitive) (s : ℂ) (l : s.re < 0) :
    ∀ᶠ z in 𝓝[≠] s, lift47 F.F z = γ z * B₁.D (1-z) := by
  filter_upwards [meroGerm47 F.entire B₁.mero _ (common47 B₁ F) s,B₁.equation s l,
    nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (gt_mem_nhds l))] with z e f t
  rw [regularized47 B₁ F hs,f] at e
  exact mul_left_cancel₀ (off47 z (.inl t)) e

theorem FL47.same (A V : FL47 Z χ) : A.F = V.F := by
  refine glue47 A.entire V.entire (max A.R V.R) ?_
  intro z h
  rw [A.right z ((le_max_left _ _).trans_lt h),V.right z ((le_max_right _ _).trans_lt h)]

end Spec
end Estimate
end MX19
