import Cut37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


variable {s l : ℝ} {f : ℂ → ℝ}
def onH37 (f : ℂ → ℝ) (w : ℍ) := f w
theorem Classical37.cont (hf : Classical37 l f) : Continuous (onH37 f) := by
  obtain ⟨_,_,_,_,j,_,_⟩ := hf
  exact continuous_iff_continuousAt.mpr fun w =>
    (j.f0 w w.im_pos).comp UpperHalfPlane.continuous_coe.continuousAt

theorem convert37 (g : ℂ → ℝ) (u : ∀ w, ¬ H37 w → g w = 0) :
    (∫ w : ℍ, w.im^2 * g w) = ∫ x, g x := by
  have t := integral37 (fun w : ℂ => w.im^2 * g w) univ
  rw [Measure.restrict_univ] at t
  refine t.trans ?_
  rw [image_univ]
  refine (setIntegral_congr_fun UpperHalfPlane.measurableEmbedding_coe.measurableSet_range
    (g:=g) ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  · rintro _ ⟨w,rfl⟩
    have a := w.im_ne_zero
    change w.im^2 * g w / w.im^2 = g w
    field_simp
  intro w v
  exact u w (fun h => v ⟨⟨w,h⟩,rfl⟩)

def sum37 (z : ℍ) (s : ℝ) (f b d : ℂ → ℝ) (x : ℂ) :=
  second37 z s (X37 z) (XX37 z) x * f x + second37 z s (Y37 z) (YY37 z) x * f x -
  (cut37 z s x * b x + cut37 z s x * d x)

theorem zero37 (z : ℍ) (e : 0 < s) {a b c d : ℂ → ℝ}
    (x : Jet37 f a b 1) (y : Jet37 f c d Complex.I) :
    (∫ w : ℍ, w.im^2 * sum37 z s f b d w) = 0 := by
  have i := cutJet37 z s (U37x z)
  have j := cutJet37 z s (U37y z)
  have r := compact37c z s
  have q := compact37h z s
  have t := fun w hw => off37 z e w hw (X37 z) (XX37 z)
  have u := fun w hw => off37 z e w hw (Y37 z) (YY37 z)
  have v := green37 r q i x (fun w hw => (t w hw).1)
    (fun w hw => (t w hw).2.1) (fun w hw => (t w hw).2.2)
  have m := green37 r q j y (fun w hw => (u w hw).1)
    (fun w hw => (u w hw).2.1) (fun w hw => (u w hw).2.2)
  have i₁ := int37 r q i.f2 x.f0 (fun w hw => (t w hw).2.2)
  have i₂ := int37 r q j.f2 y.f0 (fun w hw => (u w hw).2.2)
  have i₃ := int37 r q i.f0 x.f2 (fun w hw => (t w hw).1)
  have i₄ := int37 r q j.f0 y.f2 (fun w hw => (u w hw).1)
  rw [convert37 _ (by intro w hw;simp [sum37,second37,cut37,hw])]
  unfold sum37
  refine (integral_sub (i₁.add i₂) (i₃.add i₄)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i₁ i₂,integral_add i₃ i₄,v,m,sub_self]

end Spec
end Estimate
end MX19
