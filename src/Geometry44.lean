import Frob44
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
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

open Module Module.End
def Correspondence44 (geo : ∀ (_p _k d : ℕ), Module.End ℂ (Fin d → ℂ) → Prop)
    (weight : ℕ → Prop) : Prop := ∀ {n k : ℕ} {F : Field31} {L : ℕ → ℝ},
    Squarefree n → weight k → Even k → Eigenline44 n true k F L →
    arith41 F k 1 ≠ 0 → ∀ {p l : ℕ}, p.Prime → l.Prime → ¬ p ∣ n*l →
    ∃ U : Module.End ℂ (Fin 2 → ℂ), geo p k 2 U ∧
      U.charpoly = Polynomial.X^2 - Polynomial.C (arith41 F k p / arith41 F k 1) *
        Polynomial.X + Polynomial.C ((p:ℂ)^(k-1))

/-- Eichler--Shimura, Scholl 1.2.4(i) and Deligne purity. Complex coordinates are taken
after fixing an embedding on the coefficient field. -/
structure Realization44 where
  geometric : ∀ (_p _k d : ℕ), Module.End ℂ (Fin d → ℂ) → Prop
  jacobian : Correspondence44 geometric (fun k => k = 2)
  scholl : Correspondence44 geometric (fun k => 2 < k)
  weil : ∀ {p k d : ℕ} {U : Module.End ℂ (Fin d → ℂ)} {c : ℂ},
    p.Prime → 2 ≤ k → geometric p k d U → U.HasEigenvalue c →
    ‖c‖^2 = (p:ℝ)^(k-1)

theorem auxiliary44 (hp : p.Prime) (v : ¬ p ∣ n) : ∃ l : ℕ, l.Prime ∧ ¬ p ∣ n*l := by
  obtain ⟨l,g,hl⟩ := Nat.exists_infinite_primes (p+1)
  refine ⟨l,hl,fun a => ?_⟩
  have e := (Nat.prime_dvd_prime_iff_eq hp hl).mp ((hp.dvd_mul.mp a).resolve_left v)
  omega

theorem characteristic44 {U : Module.End ℂ (Fin 2 → ℂ)} {a b : ℂ}
    (h : U.charpoly = Polynomial.X^2 - Polynomial.C a * Polynomial.X + Polynomial.C b) :
    ∃ c, U.HasEigenvalue c ∧ c^2 + b = a*c := by
  obtain ⟨c,hc⟩ := U.exists_eigenvalue
  have w := (U.hasEigenvalue_iff_isRoot_charpoly c).mp hc
  rw [h,Polynomial.IsRoot.def] at w
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at w
  exact ⟨c,hc,by linear_combination w⟩

def Realization44.deligne (G : Realization44) : Deligne44 where
  geometric := G.geometric
  weil := G.weil
  realize := by
    intro n k F L sf hk ev s nz p hp v
    obtain ⟨l,hl,good⟩ := auxiliary44 hp v
    have z : Correspondence44 G.geometric (fun a => a = k) := by
      intro m a H T f w
      change a = k at w
      subst a
      rcases hk.eq_or_lt with h|h
      · exact G.jacobian f h.symm
      exact G.scholl f h
    obtain ⟨U,u,t⟩ := z sf rfl ev s nz hp hl good
    obtain ⟨c,hc,e⟩ := characteristic44 t
    exact ⟨2,U,c,u,hc,e⟩

end Spec
end Estimate
end MX19
