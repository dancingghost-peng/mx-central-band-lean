import Height40
import Ode40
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
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

namespace Eigen37
variable (e : Eigen37 l f)
include e

theorem cont40 (z : ℂ) (hz : H37 z) : ContinuousAt (plane40 f) z :=
  pairC40 ((e.1.jet 1).f0 z hz) ((e.2.jet 1).f0 z hz)

theorem c1 (r z : ℂ) (hz : H37 z) : ContinuousAt (pd40 r f) z :=
  pairC40 ((e.1.jet r).f1 z hz) ((e.2.jet r).f1 z hz)

theorem c2 (r z : ℂ) (hz : H37 z) : ContinuousAt (pdd40 r f) z :=
  pairC40 ((e.1.jet r).f2 z hz) ((e.2.jet r).f2 z hz)

theorem dy40 (hy : 0 < y) : HasDerivAt (mode40 (plane40 f)) (mode40 (pd40 Complex.I f) y) y := by
  refine heightD40 e.cont40 (e.c1 _) ?_ hy
  intro x t ht
  exact pairD40 (r:=coord37 f Complex.re) (s:=coord37 f Complex.im) (p:=pt40 x)
    (alongY40 (x:=x) (y:=t) ((e.1.jet Complex.I).d0 _ ht))
    (alongY40 (x:=x) (y:=t) ((e.2.jet Complex.I).d0 _ ht))

theorem dyy40 (hy : 0 < y) :
    HasDerivAt (mode40 (pd40 Complex.I f)) (mode40 (pdd40 Complex.I f) y) y := by
  refine heightD40 (e.c1 _) (e.c2 _) ?_ hy
  intro x t ht
  exact pairD40 (r:=partial37 Complex.I (coord37 f Complex.re))
    (s:=partial37 Complex.I (coord37 f Complex.im)) (p:=pt40 x)
    (alongY40 (x:=x) (y:=t) ((e.1.jet Complex.I).d1 _ ht))
    (alongY40 (x:=x) (y:=t) ((e.2.jet Complex.I).d1 _ ht))

theorem dxx40 (hy : 0 < y) (p : Function.Periodic (fun x => plane40 f (pt40 x y)) 1) :
    mode40 (pdd40 1 f) y = -((2*π:ℂ)^2)*mode40 (plane40 f) y := by
  apply partTwice40 (v:=fun x => pd40 1 f (pt40 x y)) p _ _ (atPt40 (e.c2 _) hy)
  · intro x
    exact pairD40 (r:=coord37 f Complex.re) (s:=coord37 f Complex.im)
      (p:=fun t => pt40 t y)
      (alongX40 (x:=x) (y:=y) ((e.1.jet 1).d0 _ hy))
      (alongX40 (x:=x) (y:=y) ((e.2.jet 1).d0 _ hy))
  intro x
  exact pairD40 (r:=partial37 1 (coord37 f Complex.re))
    (s:=partial37 1 (coord37 f Complex.im)) (p:=fun t => pt40 t y)
    (alongX40 (x:=x) (y:=y) ((e.1.jet 1).d1 _ hy))
    (alongX40 (x:=x) (y:=y) ((e.2.jet 1).d1 _ hy))

theorem modeEq40 (p : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => plane40 f (pt40 x y)) 1) :
    Eq40 l (mode40 (plane40 f)) := by
  refine Eq40.mk' (v:=mode40 (pd40 Complex.I f)) (fun _ => e.dy40) ?_
  intro y hy
  have z : mode40 (pdd40 Complex.I f) y =
      (-(l:ℂ)/(y:ℂ)^2) * mode40 (plane40 f) y - mode40 (pdd40 1 f) y := by
    let c := -(l:ℂ)/(y:ℂ)^2
    have a := (continuous_const.mul (toneC40.mul (atPt40 e.cont40 hy)) :
      Continuous (fun x => c * (tone31 1 x * plane40 f (pt40 x y)))).intervalIntegrable (μ:=volume) 0 1
    have b := (toneC40.mul (atPt40 (e.c2 1) hy)).intervalIntegrable (μ:=volume) 0 1
    change IntervalIntegrable (fun x => c * (tone31 1 x * plane40 f (pt40 x y))) volume 0 1 at a
    change IntervalIntegrable (fun x => tone31 1 x * pdd40 1 f (pt40 x y)) volume 0 1 at b
    unfold mode40 four31
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub a b]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [c]
    rw [e.planeEq40 x hy,mul_sub,mul_left_comm]
  rw [e.dxx40 hy (p y hy)] at z
  convert! e.dyy40 hy using 1
  rw [z,potential40,Complex.real_smul]
  push_cast
  ring
end Eigen37

end Spec
end Estimate
end MX19
