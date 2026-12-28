import Fricke33
import Unfold33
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

variable {n : ℕ}
theorem wmp33 (hn : n ≠ 0) : MeasurePreserving (W33 hn) :=
  measurePreserving_smul (frickeMat33 hn) volume
theorem wemb33 (hn : n ≠ 0) : MeasurableEmbedding (W33 hn) :=
  measurableEmbedding_const_smul (frickeMat33 hn)

theorem flipFD33 (sf : Squarefree n) : FD33 n (W33 sf.ne_zero '' region33 n) where
  meas := (wemb33 _).measurableSet_image.mpr (actual33 sf).meas
  cover := by
    filter_upwards [(wmp33 sf.ne_zero).quasiMeasurePreserving.ae (actual33 sf).cover] with z hz
    obtain ⟨g,hg,h⟩ := hz
    obtain ⟨b,hb,e⟩ := wconj33 sf.ne_zero hg
    exact ⟨b,hb,_,h,by rw [e,wtwice33]⟩
  unique := by
    rintro g hg _ ⟨z,hz,rfl⟩ ⟨y,hy,e⟩
    obtain ⟨b,hb,he⟩ := wconj33 sf.ne_zero hg
    have m : b • z ∈ region33 n := by
      have t := congrArg (W33 sf.ne_zero) e
      rw [wtwice33,he,wtwice33] at t
      exact t ▸ hy
    have fix (u : ℍ) : g • u = u := by
      apply (Function.Involutive.injective (wtwice33 sf.ne_zero))
      rw [he]
      rcases (actual33 sf).unique b hb z hz m with rfl|rfl
      · rw [one_smul]
      rw [SL_neg_smul,one_smul]
    let u : ℍ := ⟨2*Complex.I,by simp⟩
    have hu : u ∈ 𝒟ᵒ := by
      change 1 < Complex.normSq (2*Complex.I) ∧ |(2*Complex.I).re| < 1/2
      norm_num [Complex.normSq_apply]
    exact eq_one_or_neg_one_of_mem_fdo_mem_fdo hu (by rw [fix];exact hu)

theorem flip33 (sf : Squarefree n) {F : ℍ → ℂ} (st : Stable33 n F) :
    ∫ z in region33 n, F z = ∫ z in region33 n, F (W33 sf.ne_zero z) := by
  rw [(actual33 sf).eq (flipFD33 sf) st]
  exact (wmp33 _).setIntegral_image_emb (wemb33 _) _ _

theorem scaleW33 {q p : ℕ} (sf : Squarefree (q*p)) (F : Field31) (z : ℍ) :
    pull33 (dilate31 p F) (W33 sf.ne_zero z) =
    pull33 F (W33 (left33 sf).ne_zero z) := by
  have hp := right_ne_zero_of_mul sf.ne_zero
  have e : (p:ℂ) * (W33 sf.ne_zero z:ℂ) = (W33 (left33 sf).ne_zero z:ℂ) := by
    rw [wcoe33,wcoe33,Nat.cast_mul]
    field_simp
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,add_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at a b
  rw [pull33,pull33,dilate31,a,b]

end Spec

end Estimate
end MX19
