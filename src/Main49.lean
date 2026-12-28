import Scale49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

theorem main_wave (H i X d j v : ℕ) (r f f' : ℤ) (z y : ℝ)
    (hd : 4 ≤ (Qs d).n) :
    let a := normalized H i X d j v r
    let M' := ((M H i).n:ℝ)
    let Q := ((Qs d).n:ℝ)
    a.main f f' z y =
      (one.bump ((a.left z + r*y)/(N H i).n):ℂ) *
      wave (M'*f/Q) (M'*f'/Q) (f*X/Q/a.left z) (f'*X/Q/a.right z) (y/Q) ((y+a.step z)/Q) := by
  intro a M' Q
  rw [← combine (Qs d) (M H i) hd f f' y (y+a.step z) (a.left z) (a.right z) X,
    ← scale_bump]
  change (((amp48 H i d:ℂ) * ((N H i).bump (a.left z + r*y):ℂ)) *
    (fQ (Qs d) (M H i) f y * star (fQ (Qs d) (M H i) f' (y+a.step z)))) *
    char25 (a.phase f f' z y) = _
  change _ = ((N H i).bump (a.left z+r*y):ℂ) *
      ((amp48 H i d:ℂ) * (fQ (Qs d) (M H i) f y * star (fQ (Qs d) (M H i) f' (y+a.step z))) *
        char25 (a.phase f f' z y))
  ring
theorem main_support (H i X d j v : ℕ) (r f f' : ℤ) (z y : ℝ)
    (h : (normalized H i X d j v r).main f f' z y ≠ 0) :
    let a := normalized H i X d j v r
    let Q := ((Qs d).n:ℝ)
    (Q < 2*y ∧ y ≤ 5*Q) ∧ (Q < 2*(y+a.step z) ∧ y+a.step z ≤ 5*Q) := by
  intro a Q
  constructor
  · apply q_window
    intro hq
    apply h
    have he : a.amp f y = 0 := by
      change fQ (Qs d) (M H i) f y = 0
      simp [fQ,hq]
    change a.main _ _ _ _ = _
    rw [Profiles23.main,he,zero_mul,mul_zero,zero_mul]
  · apply q_window
    intro hq
    apply h
    have he : a.amp f' (y+a.step z) = 0 := by
      change fQ (Qs d) (M H i) f' (y+a.step z) = 0
      simp [fQ,hq]
    change a.main _ _ _ _ = _
    rw [Profiles23.main,he,star_zero,mul_zero,mul_zero,zero_mul]
end MX49
