import Source46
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


theorem noPole47 {p : ℕ} (hp : p.Prime) {β : ℂ} (h : ‖β‖ < p)
    (χ : Char45 q) {z : ℂ} (hz : z.re < 0) :
    1 - β * χ⁻¹ (p:ZMod q) * mon46 p (-(1-z)) ≠ 0 := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have p0 : (0:ℝ) < p := by linarith
  have r : (p:ℝ)^(-(1-z)).re ≤ (p:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le p1 (by simp; linarith)
  have a : ‖β * χ⁻¹ (p:ZMod q) * mon46 p (-(1-z))‖ < 1 := by
    rw [norm_mul,norm_mul,monReal46 p0]
    refine lt_of_le_of_lt (mul_le_mul
      (mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)) r
        (by positivity) (norm_nonneg _)) ?_
    rwa [← div_eq_mul_inv,div_lt_one p0]
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at a
  exact lt_irrefl _ a

theorem Local46.regular47 (j : Local46) (χ : Char45 q) {s : ℂ} (hs : s.re < 0) :
    ContinuousAt (fun z => j.atS χ z) s := by
  cases j with
  | root p hp n t => simp only [Local46.atS,mon46]; fun_prop
  | num p hp α => simp only [Local46.atS,mon46]; fun_prop
  | den p hp β h =>
    simp only [Local46.atS]
    have t : ContinuousAt (fun z => 1 - β * χ⁻¹ (p:ZMod q) * mon46 p (-(1-z))) s := by
      unfold mon46
      fun_prop
    exact t.inv₀ (noPole47 hp h χ hs)

def badAt47 (J : List Local46) (χ : Char45 q) (z : ℂ) :=
  (J.map (Local46.atS χ z)).prod

theorem badRegular47 (J : List Local46) (χ : Char45 q) {s : ℂ} (hs : s.re < 0) :
    ContinuousAt (badAt47 J χ) s := by
  induction J with
  | nil => exact continuousAt_const
  | cons j J ih =>
    exact (j.regular47 χ hs).mul ih

theorem gammaRegular47 (r : archReg46 G) (J : List Local46) (δ : Fin m → ℂ)
    (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) {s : ℂ} (hs : s.re < 0) :
    ContinuousAt (fun z => G z * badAt47 J χ z * tate46 δ ψ χ z) s := by
  have e : ContinuousAt G s := ((r _ _ le_rfl hs).hol s ⟨le_rfl,le_rfl⟩).continuousAt
  refine (e.mul (badRegular47 J χ hs)).mul ?_
  unfold tate46 mon46
  fun_prop

end Spec
end Estimate
end MX19
