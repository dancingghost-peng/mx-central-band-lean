import Progress60
import Census60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}
theorem live_eq : (∑ i : s.I, (s.selected i).total) = s.expanded := by
  unfold selected
  rw [sum_coe_sort s.live (fun i => (s.lane i).total),live,sum_filter_of_ne]
  · let fn := fun y : Σ _ : Tuple, Bool × ℕ =>
      ∑ x ∈ (s.support y.1).filter (fun x => y.1.stamp x = y.2), s.cross y.1 x
    have he (i : s.Input) : (s.lane i).total = fn i.val :=
      s.piece_eq (s.valid (mem_sigma.mp i.property).1) i.val.2
    simp_rw [he]
    rw [sum_coe_sort (s.paths.sigma s.stamps) fn,Finset.sum_sigma]
    apply sum_congr rfl
    intro b _
    exact sum_fiberwise_of_maps_to (s:=s.support b) (t:=s.stamps b) (g:=b.stamp)
      (fun _ hx => mem_image_of_mem _ hx) (s.cross b)
  · intro i _ h
    have ho : (s.lane i).c ≤ (s.lane i).e := (s.valid (mem_sigma.mp i.property).1).ord
    exact of_not_not fun ha => h ((s.lane i).off ho ha)

theorem table_eq (a : Tape H Q K f z s.I) (he : a.s=s.selected) :
    a.sum=s.expanded := by
  rw [←s.live_eq,Tape.sum,Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [←show a.s i=s.selected i by rw [he]]
  unfold Lane.total
  conv_rhs => rw [←sum_coe_sort]
  rfl
end Scene

end MX60
