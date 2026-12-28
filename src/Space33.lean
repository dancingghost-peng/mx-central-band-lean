import Flip33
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

def next33 (b : Bool) (p : ℕ) := if b then p else 1
def hd33 (g : G33) (z : ℍ) : ℂ := (g 1 0:ℂ)*z + g 1 1
abbrev Factors33 := Bool → ℕ → ℂ → ℂ

structure Forms33 (U : CuspSpace32) (J : Factors33) : Prop where
  phase : ∀ h k t, J h k t * star (J h k t) = 1
  one : ∀ h k, J h k 1 = 1
  symm : ∀ {n} (sf : Squarefree n) h k z, J h k (W33 sf.ne_zero z:ℂ) = star (J h k (z:ℂ))
  auto : ∀ {n}, Squarefree n → ∀ {h k F}, F ∈ U n h k →
    ∀ g ∈ Gamma0 n, ∀ z : ℍ, pull33 F (g • z) = J h k (hd33 g z) * pull33 F z
  lp : ∀ {n}, Squarefree n → ∀ {h k F}, F ∈ U n h k →
    MemLp (pull33 F) 2 (volume.restrict (region33 n))
  linear : ∀ n h k, ∀ (t : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → Field31),
    (∀ d ∈ t, F d ∈ U n h k) → (fun x y => ∑ d ∈ t, c d * F d x y) ∈ U n h k
  up : ∀ {n p}, Squarefree (n*p) → p.Prime → ∀ {h k F}, F ∈ U n h k →
    ∀ b, dilate31 (next33 b p) F ∈ U (n*p) h k
  fricke : ∀ {n} (sf : Squarefree n), ∀ {h k F}, F ∈ U n h k →
    ∃ G ∈ U n h k, ∀ z, pull33 F (W33 sf.ne_zero z) = J h k (z:ℂ) * pull33 G z
  trace : ∀ {n p} [Fact p.Prime], Squarefree (n*p) → ∀ {h k G}, G ∈ U (n*p) h k →
    ∃ H ∈ U n h k, ∀ z, pull33 H z =
      ∑ i, star (J h k (hd33 (gammaRep33 n p i) z)) * pull33 G (gammaRep33 n p i • z)

theorem dilone33 (F : Field31) : dilate31 1 F = F := by funext x y;simp [dilate31]
theorem dildil33 (d e : ℕ) (F : Field31) :
    dilate31 d (dilate31 e F) = dilate31 (d*e) F := by
  funext x y
  simp only [dilate31,Nat.cast_mul]
  congr 1 <;> ring

variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}
theorem Forms33.st (a : Forms33 U J) (sf : Squarefree n)
    (f : F ∈ U n h k) (g : G ∈ U n h k) : Stable33 n (dot33 F G) := by
  intro b hb z
  rw [dot33,dot33,a.auto sf f b hb,a.auto sf g b hb,star_mul]
  linear_combination pull33 F z * star (pull33 G z) * a.phase h k (hd33 b z)

theorem Forms33.int (a : Forms33 U J) (sf : Squarefree n)
    (f : F ∈ U n h k) (g : G ∈ U n h k) : IntegrableOn (dot33 F G) (region33 n) := by
  exact (a.lp sf f).integrable_mul (a.lp sf g).star

theorem Forms33.stay (a : Forms33 U J) (sf : Squarefree (n*p)) (hp : p.Prime)
    (f : F ∈ U n h k) : F ∈ U (n*p) h k := by
  simpa only [next33,Bool.false_eq_true,if_false,dilone33] using a.up sf hp f false
theorem Forms33.go (a : Forms33 U J) (sf : Squarefree (n*p)) (hp : p.Prime)
    (f : F ∈ U n h k) : dilate31 p F ∈ U (n*p) h k := a.up sf hp f true

end Spec

end Estimate
end MX19
