import Tone94
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {u v w : ℝ → ℂ}

theorem heightD (hd : 0 < d) (k : ℤ) {R S : ℂ → ℂ}
    (c : ∀ z, H37 z → ContinuousAt R z) (dc : ∀ z, H37 z → ContinuousAt S z)
    (p : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => R (pt40 x t)) (S (pt40 x y)) y)
    (hy : 0 < y) : HasDerivAt (coeff d k R) (coeff d k S y) y := by
  let A (R : ℂ → ℂ) (t x : ℝ) := tone d k x * R (pt40 x t)
  have b (t : ℝ) (ht : 0 < t) : Continuous (A R t) :=
    (toneC d k).mul (atPt40 c ht)
  have e (t : ℝ) (ht : 0 < t) : Continuous (A S t) :=
    (toneC d k).mul (atPt40 dc ht)
  let D := Icc (y/2) (y+1) ×ˢ Icc (0:ℝ) d
  have h (z : ℝ × ℝ) (hz : z ∈ D) : 0 < z.1 := (half_pos hy).trans_le hz.1.1
  have co : ContinuousOn (fun z : ℝ × ℝ => A S z.1 z.2) D := by
    intro z hz
    have j : ContinuousAt (fun z : ℝ × ℝ => pt40 z.2 z.1) z := by
      simp_rw [xy40]
      fun_prop
    exact (((toneC d k).continuousAt.comp continuousAt_snd).mul
      ((dc (pt40 z.2 z.1) (h z hz)).comp (f:=fun r : ℝ × ℝ => pt40 r.2 r.1) j)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn co
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=d) (μ:=volume) (F:=A R) (F':=A S) (bound:=fun _ => C)
    (Icc_mem_nhds (half_lt_self hy) (show y < y+1 by linarith)) ?_
    ((b y hy).intervalIntegrable 0 d) (e _ hy).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Ioi_mem_nhds hy] with s hs
    exact (b s hs).aestronglyMeasurable
  · filter_upwards with x hx t ht
    exact hC (t,x) ⟨ht,by rw [uIoc_of_le hd.le] at hx;exact ⟨hx.1.le,hx.2⟩⟩
  filter_upwards with x _ t ht
  exact (p x t ((half_pos hy).trans_le ht.1)).const_mul _


variable (e : Eigen37 l f) (hd : 0 < d) (k : ℤ)
include e hd k
theorem dy (hy : 0 < y) : HasDerivAt (coeff d k (plane40 f)) (coeff d k (pd40 Complex.I f) y) y := by
  refine heightD hd k e.cont40 (e.c1 _) ?_ hy
  intro x t ht
  exact pairD40 (r:=coord37 f Complex.re) (s:=coord37 f Complex.im) (p:=pt40 x)
    (alongY40 (x:=x) (y:=t) ((e.1.jet Complex.I).d0 _ ht))
    (alongY40 (x:=x) (y:=t) ((e.2.jet Complex.I).d0 _ ht))

theorem dyy (hy : 0 < y) :
    HasDerivAt (coeff d k (pd40 Complex.I f)) (coeff d k (pdd40 Complex.I f) y) y := by
  refine heightD hd k (e.c1 _) (e.c2 _) ?_ hy
  intro x t ht
  exact pairD40 (r:=partial37 Complex.I (coord37 f Complex.re))
    (s:=partial37 Complex.I (coord37 f Complex.im)) (p:=pt40 x)
    (alongY40 (x:=x) (y:=t) ((e.1.jet Complex.I).d1 _ ht))
    (alongY40 (x:=x) (y:=t) ((e.2.jet Complex.I).d1 _ ht))

theorem dxx (hy : 0 < y) (p : Function.Periodic (fun x => plane40 f (pt40 x y)) d) :
    coeff d k (pdd40 1 f) y = -((freq d k:ℂ)^2)*coeff d k (plane40 f) y := by
  apply twice k hd (v:=fun x => pd40 1 f (pt40 x y)) p _ _ (atPt40 (e.c2 _) hy)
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

theorem modeEq (p : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => plane40 f (pt40 x y)) d) :
    ∀ y, 0 < y → HasDerivAt (coeff d k (pd40 Complex.I f))
      ((freq d k ^ 2 - l/y^2) • coeff d k (plane40 f) y) y := by
  intro y hy
  have z : coeff d k (pdd40 Complex.I f) y =
      (-(l:ℂ)/(y:ℂ)^2) * coeff d k (plane40 f) y - coeff d k (pdd40 1 f) y := by
    let c := -(l:ℂ)/(y:ℂ)^2
    have a := (continuous_const.mul ((toneC d k).mul (atPt40 e.cont40 hy)) :
      Continuous (fun x => c * (tone d k x * plane40 f (pt40 x y)))).intervalIntegrable (μ:=volume) 0 d
    have b := ((toneC d k).mul (atPt40 (e.c2 1) hy)).intervalIntegrable (μ:=volume) 0 d
    change IntervalIntegrable (fun x => c * (tone d k x * plane40 f (pt40 x y))) volume 0 d at a
    change IntervalIntegrable (fun x => tone d k x * pdd40 1 f (pt40 x y)) volume 0 d at b
    unfold coeff cf
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub a b]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [c]
    rw [e.planeEq40 x hy,mul_sub,mul_left_comm]
  rw [dxx e hd k hy (p y hy)] at z
  convert! dyy e hd k hy using 1
  rw [z,Complex.real_smul]
  push_cast
  ring

end MX94
