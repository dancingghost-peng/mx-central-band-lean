import End45
import CheckPNT45
import PntLib45Wiener
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open MX18 MX
open Finset
theorem pnt44_unconditional : PNT44 := by
  apply pntFromAP45
  exact WeakPNT_AP (q:=4) (a:=3) (by decide) (by decide) (by decide)

structure ArithmeticPNT45 where
  frob : Realization44
  gl : GLtwo44
  cat : Catalog44
  sym : Transfer44 gl cat
  rs : RS44 cat
  localData : ∀ (r : cat.Label), 2 ≤ cat.rank r → cat.rank r ≤ 5 →
    Nonempty (Source45 (cat.coeff r) (cat.rank r*(cat.rank r+1)/2))

def ArithmeticPNT45.arithmetic (S : ArithmeticPNT45) : Arithmetic45 :=
  ⟨S.frob,S.gl,S.cat,S.sym,S.rs,S.localData,pnt44_unconditional⟩

set_option maxRecDepth 26000 in
theorem voronoi_pnt_eight45 (L : Foundations43)
    (A : ArithmeticPNT45)
    (R : References42)
    {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact voronoi_eight45 L A.arithmetic R heps mother g D₀ hD q₀

#print axioms WeakPNT_AP
#print axioms pnt44_unconditional
#print ArithmeticPNT45
#check voronoi_pnt_eight45
#print axioms voronoi_pnt_eight45

end Spec
end Estimate
end MX19
