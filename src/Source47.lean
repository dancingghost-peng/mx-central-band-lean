import Common47
import Root47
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


/-- One prime table and one normalization for the entire family. BB and FL
are separate theorems. No continuation or dual function is shared by fiat. -/
structure TwistData47 (d q : ℕ) [Fact q.Prime] (Z : Nat.Primes → Fin m → ℂ)
    (c : ℂ) (J : List Local46) (G : ℂ → ℂ) where
  psi : AddChar (ZMod q) ℂ
  nontrivial : psi ≠ 1
  kl : Deligne45 m psi
  central : ‖∏ i, Z ⟨q,Fact.out⟩ i‖ = 1
  bb : ∀ η : Char45 q, η.Even → η.IsPrimitive → (η^2).IsPrimitive →
    Nonempty (BB47 d (shiftRoots47 c Z) η (gamma47 c G J (Z ⟨q,Fact.out⟩) psi (η^2)))
  fl : ∀ η : Char45 q, η.Even → η.IsPrimitive → (η^2).IsPrimitive →
    Nonempty (FL47 (shiftRoots47 c Z) (η^2))

structure Source47 (a : ℕ → ℂ) (d m : ℕ) where
  w : ℝ → ℝ
  one : w 1 = 1
  sup : ∀ x, |w x| ≤ 1
  smooth : Window46 w
  ordinary : Ordinary45 a w
  realGamma : ℂ → ℂ
  realRegular : archReg46 realGamma
  bad : List Local46
  extra : Finset ℕ
  c : ℂ
  imaginary : c.re = 0
  Z : Nat.Primes → Fin m → ℂ
  law : ∀ p : Nat.Primes, coeffLaw47 a p.val (Z p)
  auxiliary : ∀ (q : ℕ) [Fact q.Prime], q ∉ extra → q ∉ (product46 bad).support →
    q%4 = 3 → TwistData47 d q Z c bad realGamma


variable {d : ℕ}

def Source47.family (S : Source47 a d m) (ha : Mult44 a) (a0 : a 0 = 0)
    (u : absolute44 a) : Places47 a m :=
  fun p hp => eulerFromLaw47 ha a0 u (S.law ⟨p,hp.out⟩)

def Source47.previous (S : Source47 a d m) (ha : Mult44 a) (a0 : a 0 = 0)
    (u : absolute44 a) : Source46 a m where
  w := S.w
  one := S.one
  sup := S.sup
  smooth := S.smooth
  ordinary := S.ordinary
  realGamma := S.realGamma
  realRegular := S.realRegular
  bad := S.bad
  extra := S.extra
  auxiliary := by
    intro q hq x y r
    let P := S.auxiliary q x y r
    let E := S.family ha a0 u
    refine ⟨P.psi,P.nontrivial,P.kl,E q,P.central,?_⟩
    intro η even pr sq _
    obtain ⟨A⟩ := P.bb η even pr sq
    obtain ⟨T⟩ := P.fl η even pr sq
    exact ⟨unweighted47 (E := E) (d := d) ha u S.imaginary S.realRegular sq
      (J := S.bad) (ψ := P.psi) A T⟩

structure Arithmetic47 where
  frob : Realization44
  gl : GLtwo44
  cat : Catalog44
  sym : Transfer44 gl cat
  rs : RS44 cat
  localData : ∀ (r : cat.Label), 2 ≤ cat.rank r → cat.rank r ≤ 5 →
    Nonempty (Source47 (cat.coeff r) (cat.rank r) (cat.rank r*(cat.rank r+1)/2))

theorem Arithmetic47.bb (A : Arithmetic47) : BBInput44 A.cat := by
  intro r p J s hp _ lo hi abs
  obtain ⟨D⟩ := A.localData r lo hi
  have hm : 1 ≤ A.cat.rank r*(A.cat.rank r+1)/2 := by
    have b := Nat.mul_le_mul lo (Nat.add_le_add_right lo 1)
    omega
  exact ⟨((D.previous (A.rs.mult r) (A.cat.zero r) abs).previous abs).factors.raw hp hm (A.cat.zero _) abs⟩

def Arithmetic47.previous (A : Arithmetic47) (pnt : PNT44) : Arithmetic44 :=
  ⟨A.frob,A.gl,A.cat,A.sym,A.rs,A.bb,pnt⟩

end Spec
end Estimate
end MX19
