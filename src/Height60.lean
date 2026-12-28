import Census60
import Reflect60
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

namespace Lane
variable (s : Lane)
def topD : ℝ := ((s.a:ℝ)+s.e*s.j)*s.U
theorem heightZ (h : s.E.Nonempty) : s.Z ≤ s.topD := by
  obtain ⟨x,hx⟩ := h
  have hu := (s.label_band.2 _ (mem_image_of_mem s.lab hx)).1
  have hd : |(s.D x:ℝ)|=(s.lab x:ℝ) := by
    rw [s.signed_det hx];cases s.flip <;> simp [direction]
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
  apply hu.le.trans
  rw [←hd,D,Int.cast_sub]
  apply (abs_sub _ _).trans
  unfold topD
  rw [add_mul]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,abs_mul,Nat.abs_cast]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.hbound ha) (by positivity))
    (mul_le_mul_of_nonneg_left (s.hbound hb) (by positivity))

theorem vol : s.C*s.g=(s.K.n:ℝ)*s.J₁*s.J₂ := by
  unfold C;rw [s.first,s.j₂];push_cast;ring

theorem y_le : s.Y ≤ s.Q.n := by
  have hb := s.hb
  have hv := s.hV
  have he := (Nat.le_of_dvd hb s.dc).trans (Nat.le_mul_of_pos_left _ hv)
  rw [Y,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

theorem prefix_le : (s.K.n:ℝ)*s.J₁ ≤ s.C := by
  have h := Nat.le_of_dvd s.hp (show s.J₁ ∣ s.P from ⟨_,s.first⟩)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
end Lane

namespace Scene
variable (s : Scene)
theorem live_props (i : s.I) :
    (s.selected i).E.Nonempty ∧ (s.selected i).c ≤ (s.selected i).e ∧ (s.selected i).active := by
  refine ⟨?_,(s.valid (mem_sigma.mp i.val.property).1).ord,(mem_filter.mp i.property).2⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp (mem_sigma.mp i.val.property).2
  obtain ⟨hm,hd⟩ := mem_filter.mp hx
  have h : x ∈ (s.selected i).shellSet := mem_filter.mpr ⟨hm,hd,he⟩
  exact ⟨_,((s.selected i).write_pair h).1⟩

theorem pool_size (i : s.I) :
    (s.selected i).J₁ ∈ s.S ∧ (s.selected i).J₂ ∈ s.S ∧
    (s.selected i).c ∈ s.C ∧ (s.selected i).r.natAbs ≤ s.R := by
  have a := s.valid (mem_sigma.mp i.val.property).1
  exact ⟨a.hj,a.hl,a.hc,a.size⟩
end Scene

end MX60
