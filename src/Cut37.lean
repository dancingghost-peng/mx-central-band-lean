import Coord37
import Cap37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


open scoped Classical

def cut37 (z : ℍ) (s : ℝ) (x : ℂ) :=
  if H37 x then cap37 3 (s-U37 z x) else 0
def first37 (z : ℍ) (s : ℝ) (a : ℂ → ℝ) (x : ℂ) :=
  if H37 x then -3 * cap37 2 (s-U37 z x) * a x else 0
def second37 (z : ℍ) (s : ℝ) (a b : ℂ → ℝ) (x : ℂ) :=
  if H37 x then 6 * cap37 1 (s-U37 z x) * (a x)^2 - 3 * cap37 2 (s-U37 z x) * b x else 0

theorem H37near {x : ℂ} (h : H37 x) : ∀ᶠ y in 𝓝 x, H37 y :=
  (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h))
theorem H37line {x : ℂ} (h : H37 x) (v : ℂ) : ∀ᶠ t in 𝓝 (0:ℝ), H37 (x+t • v) :=
  (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousAt.eventually
    (H37near (by simpa using h))

theorem cutJet37 (z : ℍ) (s : ℝ) {a b : ℂ → ℝ} {v : ℂ} (t : Jet37 (U37 z) a b v) :
    Jet37 (cut37 z s) (first37 z s a) (second37 z s a b) v where
  f0 x h := by
    have q : ContinuousAt (fun y => cap37 3 (s-U37 z y)) x :=
      (capCont37 2).continuousAt.comp (continuousAt_const.sub (t.f0 x h))
    apply q.congr
    filter_upwards [H37near h] with y hy
    simp [cut37,hy]
  f1 x h := by
    have q : ContinuousAt (fun y => -3 * cap37 2 (s-U37 z y) * a y) x :=
      (continuousAt_const.mul ((capCont37 1).continuousAt.comp
        (continuousAt_const.sub (t.f0 x h)))).mul (t.f1 x h)
    apply q.congr
    filter_upwards [H37near h] with y hy
    simp [first37,hy]
  f2 x h := by
    have q : ContinuousAt (fun y => 6 * cap37 1 (s-U37 z y) * (a y)^2 -
        3 * cap37 2 (s-U37 z y) * b y) x :=
      ((continuousAt_const.mul ((capCont37 0).continuousAt.comp
        (continuousAt_const.sub (t.f0 x h)))).mul ((t.f1 x h).pow 2)).sub
       ((continuousAt_const.mul ((capCont37 1).continuousAt.comp
        (continuousAt_const.sub (t.f0 x h)))).mul (t.f2 x h))
    apply q.congr
    filter_upwards [H37near h] with y hy
    simp [second37,hy]
  d0 x h := by
    have b := t.d0 x h
    rw [HasLineDerivAt] at b
    have m := (capDer37 2 (s-U37 z (x+(0:ℝ) • v)) (by norm_num)).comp 0 (b.const_sub s)
    rw [HasLineDerivAt,first37,if_pos h]
    convert! m.congr_of_eventuallyEq (f₁:=fun r : ℝ => cut37 z s (x+r • v)) (by
      filter_upwards [H37line h v] with r hr
      rw [cut37,if_pos hr];rfl) using 1
    norm_num
  d1 x h := by
    have b₁ := t.d0 x h
    have b₂ := t.d1 x h
    rw [HasLineDerivAt] at b₁ b₂
    have m := (capDer37 1 (s-U37 z (x+(0:ℝ) • v)) (by norm_num)).comp 0 (b₁.const_sub s)
    have l := (m.const_mul (-3)).mul b₂
    rw [HasLineDerivAt,second37,if_pos h]
    convert! l.congr_of_eventuallyEq (f₁:=fun r : ℝ => first37 z s a (x+r • v)) (by
      filter_upwards [H37line h v] with r hr
      rw [first37,if_pos hr];rfl) using 1
    norm_num;ring

def compact37 (z : ℍ) (s : ℝ) := ((↑) : ℍ → ℂ) '' Metric.closedBall z (r37 s)
theorem compact37c (z : ℍ) (s : ℝ) : IsCompact (compact37 z s) :=
  (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
theorem compact37h (z : ℍ) (s : ℝ) : ∀ x ∈ compact37 z s, H37 x := by
  rintro _ ⟨w,_,rfl⟩
  exact w.im_pos
theorem off37 (z : ℍ) {s : ℝ} (e : 0 < s) (x : ℂ) (hx : x ∉ compact37 z s) :
    ∀ a b, cut37 z s x = 0 ∧ first37 z s a x = 0 ∧ second37 z s a b x = 0 := by
  intro a b
  by_cases m : H37 x
  · let w : ℍ := ⟨x,m⟩
    have q : ¬ 0 < s-U37 z x := by
      intro d
      change 0 < s-U37 z w at d
      rw [U37eq] at d
      have j : w ∈ ball37 z s := sub_pos.mp d
      rw [ball37eq z e] at j
      exact hx ⟨w,Metric.ball_subset_closedBall j,rfl⟩
    simp [cut37,first37,second37,m,cap37,q]
  simp [cut37,first37,second37,m]

end Spec
end Estimate
end MX19
