import Domain36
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
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

open scoped NNReal ENNReal
theorem open36 : Measure.IsOpenPosMeasure (volume : Measure ℍ) where
  open_pos U hu hn := by
    apply ne_of_gt
    rw [UpperHalfPlane.volume_eq_lintegral]
    apply (setLIntegral_pos_iff (by fun_prop)).mpr
    have t := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hu
    apply lt_of_lt_of_le (t.measure_pos volume (hn.image _))
    apply measure_mono
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,⟨z,hz,rfl⟩⟩
    change ((↑((1 / ‖(z:ℂ).im‖₊)^2 : ℝ≥0)) : ℝ≥0∞) ≠ 0
    have a : z.im ≠ 0 := z.im_ne_zero
    simp [a]

theorem vanish36 {U : CuspSpace32} (a : Forms33 U phase33) (sf : Squarefree n)
    (g : G ∈ U n h k) (co : Continuous (pull33 G))
    (e : pet32 (μ33 n) G G = 0) : pull33 G = 0 := by
  rw [μ33,Ω33,pet33] at e
  have t := a.int sf g g
  have m : ∀ z, (dot33 G G z).re = ‖pull33 G z‖^2 := by
    intro z
    simp [dot33,Complex.mul_conj,Complex.sq_norm]
  have he : ∫ z in region33 n, (dot33 G G z).re = 0 :=
    (integral_re t).trans (congrArg Complex.re e)
  have j : ∀ᵐ z ∂volume.restrict (region33 n), 0 ≤ (dot33 G G z).re :=
    Eventually.of_forall (fun z => by rw [m];positivity)
  have q := (integral_eq_zero_iff_of_nonneg_ae j t.re).mp he

  have v : ∀ᵐ z : ℍ, z ∈ region33 n → pull33 G z = 0 := by
    apply (ae_restrict_iff' (actual33 sf).meas).mp
    filter_upwards [q] with z hz
    change (dot33 G G z).re = 0 at hz
    rw [m] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  let _ := count33
  let _ := open36
  have u : ∀ᵐ z : ℍ, ∀ b : G33, b • z ∈ region33 n → pull33 G (b • z) = 0 :=
    ae_all_iff.mpr fun b => (mp33 b).quasiMeasurePreserving.ae v
  refine MeasureTheory.Measure.eq_of_ae_eq (μ:=volume) ?_ co continuous_const
  filter_upwards [u,(actual33 sf).cover] with z hv hz
  obtain ⟨b,hb,hz⟩ := hz
  have w := hv b hz
  rw [a.auto sf g b hb] at w
  exact (mul_eq_zero.mp w).resolve_left (fun he => by
    have xx := unitphase33 h k (hd33 b z)
    rw [he,zero_mul] at xx
    exact zero_ne_one xx)

theorem traceZero36 (a : Regular33 R) [Fact p.Prime] (sf : Squarefree (m*p))
    (g : New33 (atLevel33 R) (m*p) h k G)
    (co : ∀ f ∈ R h k, Continuous f) (z : ℍ) : tr35 m p h k G z = 0 := by
  obtain ⟨H,hH,eH⟩ := (cusp33 a).trace sf g.1
  have zero := g.2 m p rfl Fact.out false H hH
  rw [show next33 false p = 1 by rfl,dilone33,tracePair35 (cusp33 a).forms sf g.1 eH hH] at zero
  exact (eH z).symm.trans (congrFun (vanish36 (cusp33 a).forms (left33 sf) hH (co _ hH.1) zero) z)

end Spec

end Estimate
end MX19
