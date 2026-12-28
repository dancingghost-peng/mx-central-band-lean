import Factor46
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
def binom46 (u v : ℕ) (c z : ℂ) : Expansion45 where
  c i := if i = 0 then c else if i = 1 then z else 0
  s i := if i = 1 then u / (v:ℝ) else 1
  residue q i := if i = 1 then (u:ZMod q)*Ring.inverse (v:ZMod q) else 1

theorem binomPos46 {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (c z : ℂ) (i : ℕ) :
    0 < (binom46 u v c z).s i := by
  simp only [binom46]
  split <;> positivity

theorem binomFixed46 {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (c z : ℂ) :
    Fixed45 (binom46 u v c z) := by
  refine Fixed45.poly _ 2 (fun i h => ?_) ⟨u / (v:ℝ) + 1, by positivity, fun i =>
    ⟨(binomPos46 hu hv c z i).le,?_⟩⟩
  · simp [binom46,show i ≠ 0 by omega,show i ≠ 1 by omega]
  simp only [binom46]
  split <;> linarith [show 0 ≤ u/(v:ℝ) by positivity]

theorem binomValue46 [Fact q.Prime] (u v : ℕ) (c z : ℂ) (χ : Char45 q) (s : ℂ) :
    localSum46 (binom46 u v c z) χ s =
      c+z * χ ((u:ZMod q)*(v:ZMod q)⁻¹) * mon46 (u/(v:ℝ)) (-s) := by
  rw [localSum46,tsum_eq_sum (s:=Finset.range 2) (by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [localTerm46,binom46,show i ≠ 0 by omega,show i ≠ 1 by omega])]
  simp [Finset.sum_range_succ,localTerm46,binom46,mon46,Ring.inverse_eq_inv]

/-- Fixed Laurent factors. u/v and its reduction mod q are never independent. -/
inductive Bad46 where
  | linear (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (c z : ℂ)
  | pole (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : ‖z‖ < 1)
  | mul (D E : Bad46)

def Bad46.expand : Bad46 → Expansion45
  | .linear u v _ _ c z => binom46 u v c z
  | .pole p _ z _ => denom46 p z
  | .mul D E => D.expand.times E.expand

def Bad46.value [Fact q.Prime] (χ : Char45 q) (s : ℂ) : Bad46 → ℂ
  | .linear u v _ _ c z => c + z * χ ((u:ZMod q)*(v:ZMod q)⁻¹) * mon46 (u/(v:ℝ)) (-s)
  | .pole p _ z _ => (1-z*χ ((p:ZMod q)⁻¹)*mon46 p s)⁻¹
  | .mul D E => D.value χ s * E.value χ s

theorem Bad46.fixed (D : Bad46) : Fixed45 D.expand := by
  induction D with
  | linear u v hu hv c z => exact binomFixed46 hu hv c z
  | pole p hp z hz => exact Fixed45.inverse p hp z hz
  | mul _ _ d e => exact .times d e

theorem Bad46.pos (D : Bad46) (i : ℕ) : 0 < D.expand.s i := by
  induction D generalizing i with
  | linear u v hu hv c z => exact binomPos46 hu hv c z i
  | pole p hp z hz => simp only [expand,denom46]; have := hp.pos; positivity
  | mul _ _ d e => exact mul_pos (d _) (e _)

theorem Bad46.evaluate [Fact q.Prime] (D : Bad46) (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    D.value χ s = localSum46 D.expand χ s := by
  induction D with
  | linear u v hu hv c z => exact (binomValue46 u v c z χ s).symm
  | pole p hp z hz => exact (localInverse46 hp hz χ h).symm
  | mul D E d e => rw [value,expand,localTimes46 D.fixed E.fixed D.pos E.pos χ h,d,e]

end Spec
end Estimate
end MX19
