import Glue47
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


variable {d : ℕ} {E : Places47 a m} {η : Char45 q} {γ : ℂ → ℂ} {c : ℂ}
variable (B₁ : BB47 d (shiftRoots47 c (roots47 E)) η γ)
    (F : FL47 (shiftRoots47 c (roots47 E)) (η^2))

def true47 (c : ℂ) (F : ℂ → ℂ) (s : ℂ) := lift47 F (s+c)

theorem trueEntire47 : Differentiable ℂ (true47 c F.F) :=
  (entire47 F.entire).comp (differentiable_id.add_const c)

include B₁ in
theorem trueOrder47 (hs : (η^2).IsPrimitive) :
    order46 (true47 c F.F) :=
  complete47 (translate47 (remove47 F.order (regularized47 B₁ F hs)) c)
    (trueEntire47 F).continuous

include B₁ in
theorem trueRight47 (hs : (η^2).IsPrimitive) (hc : c.re = 0)
    (ha : Mult44 a) (u : absolute44 a) :
    EqOn (true47 c F.F) (LSeries (coeff46 a (η^2))) right47 := by
  refine identify47 u _ (trueEntire47 F).differentiableOn (max 1 F.R) ?_
  intro s h
  have h1 := (le_max_left _ _).trans_lt h
  have e : (s+c).re = s.re := by simp [hc]
  have t := F.right (s+c) (by rw [e]; exact (le_max_right _ _).trans_lt h)
  rw [regularized47 B₁ F hs,(origin47 ha u E c (η^2) h1).tprod_eq] at t
  exact mul_left_cancel₀ (off47 _ (.inr (e.symm ▸ h1 : 1 < (s+c).re))) t

theorem trueDual47 (hc : c.re = 0) (ha : Mult44 a) (u : absolute44 a) :
    EqOn (fun z => B₁.D (z-c))
      (LSeries (coeff46 (fun n => star (a n)) (η^2)⁻¹)) right47 := by
  have mapp : MapsTo (fun z => z-c) right47 right47 := by
    intro z hz
    change 1 < (z-c).re
    rw [Complex.sub_re,hc,sub_zero]
    exact hz
  have t : DifferentiableOn ℂ (fun z => B₁.D (z-c)) right47 :=
    B₁.dual.comp (differentiable_id.sub_const c).differentiableOn mapp
  refine identify47 (conjAbs47 u) _ t (max 1 B₁.R) ?_
  intro s h
  have r : B₁.R < (s-c).re := by
    rw [Complex.sub_re,hc,sub_zero]
    exact (le_max_right _ _).trans_lt h
  exact (B₁.other _ r).unique (dualOrigin47 ha u E hc _ ((le_max_left _ _).trans_lt h))

theorem reflect47 (hs : (η^2).IsPrimitive) (hc : c.re = 0)
    (ha : Mult44 a) (u : absolute44 a) {s : ℂ} (l : s.re < 0) :
    B₁.D (1-(s+c)) = conj (true47 c F.F (1-conj s)) := by
  have v : 1 < (1-s).re := by simp; linarith
  have w : 1 < (1-conj s).re := by simp; linarith
  have e := trueDual47 B₁ hc ha u (show 1-s ∈ right47 from v)
  dsimp only at e
  rw [show 1-(s+c)=1-s-c by ring,e,
    trueRight47 B₁ F hs hc ha u (show 1-conj s ∈ right47 from w),
    standard46,standard46,dualStar46,dual46]

end Spec
end Estimate
end MX19
