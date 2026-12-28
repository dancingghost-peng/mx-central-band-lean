import Tags60
import Link60
import Window60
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
variable (s : Scene)
def live := univ.filter (fun i : s.Input => (s.lane i).active)
abbrev I := ↥s.live
def selected (i : s.I) := s.lane i.val

structure Counts (H : ℕ) (z : ℝ) where
  t : ℕ
  pos : 2 ≤ t
  short : (s.S.card:ℝ) ≤ 2*(H:ℝ)^z
  radius : (s.R:ℝ) ≤ (H:ℝ)^z
  shift : ∀ j ∈ s.S, ∀ l ∈ s.S, j ≠ l → ((j-l)+(l-j)).divisors.card ≤ t
  aux : s.side.card ≤ t
  bands : ∀ b ∈ s.paths, (s.stamps b).card ≤ t
  width : ∀ i : s.I, (s.selected i).width H ≤ t
  cap : (4*(t:ℝ)^2+2*t)*t^4 ≤ T H

theorem count {H : ℕ} {z : ℝ} (a : s.Counts H z) :
    ((∑ i : s.I, (s.selected i).width H : ℕ):ℝ) ≤ T H*((H:ℝ)^z)^2 := by
  have hl : s.live.card ≤ s.paths.card*a.t := by
    apply le_trans (card_filter_le ..)
    rw [card_univ,Fintype.card_coe,card_sigma]
    exact (sum_le_sum a.bands).trans (by simp)
  have hu := s.pair_count a.pos a.shift
  have hw : (∑ i : s.I, (s.selected i).width H) ≤
      (((s.S.card^2*(a.t*a.t)+s.S.card*(s.R*a.t))*a.t^2)*a.t)*a.t := by
    have hj : s.paths.card ≤ (s.S.card^2*(a.t*a.t)+s.S.card*(s.R*a.t))*a.t^2 :=
      s.paths_count.trans (Nat.mul_le_mul hu (Nat.pow_le_pow_left a.aux _))
    apply (sum_le_sum (s:=univ) (fun i _ => a.width i)).trans
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_right _ hj))
  apply (Nat.cast_le.mpr hw).trans
  push_cast
  apply le_trans (b:=((((2*(H:ℝ)^z)^2*(a.t*(a.t:ℝ))+(2*(H:ℝ)^z)*((H:ℝ)^z*a.t))*a.t^2)*a.t)*a.t)
  · have := a.short
    have := a.radius
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right a.cap (sq_nonneg _))
  exact le_of_eq (by ring)
end Scene

end MX60
