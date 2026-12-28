import Joint47
import Local47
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

theorem genuineFE47 (hs : (η^2).IsPrimitive)
    (r : ∀ z : ℂ, z.re < 0 → ContinuousAt γ z) {z : ℂ} (hz : z.re < 0) :
    lift47 F.F z = γ z * B₁.D (1-z) := by
  have h : 1-z ∈ right47 := by change 1 < (1-z).re; simp; linarith
  have op : IsOpen right47 := isOpen_lt continuous_const Complex.continuous_re
  have dc : ContinuousAt B₁.D (1-z) := (B₁.dual.differentiableAt (op.mem_nhds h)).continuousAt
  have a : ContinuousAt (fun t => γ t * B₁.D (1-t)) z :=
    (r z hz).mul (dc.comp (f := fun t => 1-t) (continuousAt_const.sub continuousAt_id))
  exact tendsto_nhds_unique_of_eventuallyEq
    (((entire47 F.entire) z).continuousAt.continuousWithinAt (s := {z}ᶜ))
    (a.continuousWithinAt (s := {z}ᶜ)) (germ47 B₁ F hs z hz)

def unweighted47 (ha : Mult44 a) (u : absolute44 a) (hc : c.re = 0)
    (r : archReg46 G) (hs : (η^2).IsPrimitive)
    (A : BB47 d (shiftRoots47 c (roots47 E)) η (gamma47 c G J (E q).z ψ (η^2)))
    (T : FL47 (shiftRoots47 c (roots47 E)) (η^2)) :
    Unweighted46 a J G (E q).z ψ (η^2) where
  L := true47 c T.F
  holo := trueEntire47 T
  finiteOrder := trueOrder47 A T hs
  dirichlet s h := trueRight47 A T hs hc ha u (show s ∈ right47 from h)
  functional := by
    intro s h
    have t : (s+c).re < 0 := by simpa [hc]
    have l := genuineFE47 A T hs
      (fun _ ht => continuity47 hc r J (E q).z ψ (η^2) ht) t
    rw [gammaShift47,reflect47 A T hs hc ha u h] at l
    exact l

end Spec
end Estimate
end MX19
