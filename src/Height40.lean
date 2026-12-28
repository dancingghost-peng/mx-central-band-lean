import Paths40
import Tone40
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

def mode40 (R : ℂ → ℂ) (y : ℝ) := four31 (fun x => R (pt40 x y)) 1

theorem atPt40 {R : ℂ → ℂ} (c : ∀ z, H37 z → ContinuousAt R z)
    (hy : 0 < y) : Continuous (fun x => R (pt40 x y)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (c (pt40 x y) hy).comp (f:=fun t => pt40 t y)
  simp_rw [xy40]
  fun_prop

theorem heightD40 {R S : ℂ → ℂ}
    (c : ∀ z, H37 z → ContinuousAt R z) (d : ∀ z, H37 z → ContinuousAt S z)
    (p : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => R (pt40 x t)) (S (pt40 x y)) y)
    (hy : 0 < y) : HasDerivAt (mode40 R) (mode40 S y) y := by
  let A (R : ℂ → ℂ) (t x : ℝ) := tone31 1 x * R (pt40 x t)
  have b (t : ℝ) (ht : 0 < t) : Continuous (A R t) :=
    toneC40.mul (atPt40 c ht)
  have e (t : ℝ) (ht : 0 < t) : Continuous (A S t) :=
    toneC40.mul (atPt40 d ht)
  let D := Icc (y/2) (y+1) ×ˢ Icc (0:ℝ) 1
  have h (z : ℝ × ℝ) (hz : z ∈ D) : 0 < z.1 := (half_pos hy).trans_le hz.1.1
  have co : ContinuousOn (fun z : ℝ × ℝ => A S z.1 z.2) D := by
    intro z hz
    have j : ContinuousAt (fun z : ℝ × ℝ => pt40 z.2 z.1) z := by
      simp_rw [xy40]
      fun_prop
    exact ((toneC40.continuousAt.comp continuousAt_snd).mul
      ((d (pt40 z.2 z.1) (h z hz)).comp (f:=fun r : ℝ × ℝ => pt40 r.2 r.1) j)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn co
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=1) (μ:=volume) (F:=A R) (F':=A S) (bound:=fun _ => C)
    (Icc_mem_nhds (half_lt_self hy) (show y < y+1 by linarith)) ?_
    ((b y hy).intervalIntegrable 0 1) (e _ hy).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Ioi_mem_nhds hy] with s hs
    exact (b s hs).aestronglyMeasurable
  · filter_upwards with x hx t ht
    exact hC (t,x) ⟨ht,by rw [uIoc_of_le zero_le_one] at hx;exact ⟨hx.1.le,hx.2⟩⟩
  filter_upwards with x _ t ht
  exact (p x t ((half_pos hy).trans_le ht.1)).const_mul _

end Spec
end Estimate
end MX19
