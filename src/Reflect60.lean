import Plane60
import Source60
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

def recover (x : MX59.Pair) := (s.h x.1,s.h x.2)
def encodeAxis (m : ℤ) := (direction s.flip m+s.U).toNat
def encodeH (p : ℤ × ℤ) := (s.encodeAxis p.1,s.encodeAxis p.2)
def delta (p : ℤ × ℤ) := ((s.c*s.v:ℕ):ℤ)*p.1-((s.e*s.j:ℕ):ℤ)*p.2
def shellSet := (MX49.plane s.U).filter fun x => s.delta x ≠ 0 ∧
    (decide (s.delta x < 0),Nat.log 2 (s.delta x).natAbs) = (s.flip,s.bandId)

theorem read_axis {m : ℕ} (hm : m ∈ s.axesSet) :
    s.h m ∈ (MX49.frequencies s.U).erase 0 ∧ s.encodeAxis (s.h m) = m := by
  simp only [axesSet,mem_erase,mem_range] at hm
  simp only [MX49.frequencies,mem_erase,mem_Icc,encodeAxis,h,direction]
  split <;> omega

theorem write_axis {m : ℤ} (hm : m ∈ (MX49.frequencies s.U).erase 0) :
    s.encodeAxis m ∈ s.axesSet ∧ s.h (s.encodeAxis m) = m := by
  simp only [MX49.frequencies,mem_erase,mem_Icc] at hm
  simp only [axesSet,mem_erase,mem_range,h,encodeAxis,direction]
  split <;> omega

theorem stamp_iff (x : MX59.Pair) :
    (0 < det s.a s.e s.j s.U x ∧ Nat.log 2 (s.lab x) = s.bandId) ↔
    s.delta (s.recover x) ≠ 0 ∧
    (decide (s.delta (s.recover x) < 0),Nat.log 2 (s.delta (s.recover x)).natAbs)
      = (s.flip,s.bandId) := by
  let d := det s.a s.e s.j s.U x
  have e : s.delta (s.recover x) = direction s.flip d := by
    unfold d delta recover h det a
    cases s.flip <;> simp [direction];ring
  rw [e]
  change (0 < d ∧ Nat.log 2 d.toNat = s.bandId) ↔ _
  cases s.flip <;> simp only [Prod.mk.injEq,direction,Bool.false_eq_true,ite_true,ite_false,
    decide_eq_true_eq,decide_eq_false_iff_not,Int.natAbs_neg]
  all_goals
    by_cases hd : 0 < d
    · rw [show d.natAbs=d.toNat by omega];simp [hd,hd.ne',not_lt_of_ge hd.le]
    · omega

theorem read_pair {x : MX59.Pair} (hx : x ∈ s.E) :
    s.recover x ∈ s.shellSet ∧ s.encodeH (s.recover x) = x := by
  obtain ⟨he,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp he
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(s.read_axis ha).1,(s.read_axis hb).1⟩,
    (s.stamp_iff x).mp ht⟩, Prod.ext (s.read_axis ha).2 (s.read_axis hb).2⟩

theorem write_pair {x : ℤ × ℤ} (hx : x ∈ s.shellSet) :
    s.encodeH x ∈ s.E ∧ s.recover (s.encodeH x) = x := by
  obtain ⟨he,ht⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp he
  have h : s.recover (s.encodeH x) = x := Prod.ext (s.write_axis ha).2 (s.write_axis hb).2
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(s.write_axis ha).1,(s.write_axis hb).1⟩,
    (s.stamp_iff _).mpr (by rw [h]; exact ht)⟩,h⟩

theorem pair_bij : Set.BijOn s.recover ↑s.E ↑s.shellSet :=
  ⟨fun _ hx => (s.read_pair hx).1, fun _ hx _ hy h =>
    (s.read_pair hx).2.symm.trans ((congrArg s.encodeH h).trans (s.read_pair hy).2),
    fun _ hy => ⟨_,(s.write_pair hy).1,(s.write_pair hy).2⟩⟩
end Lane

end MX60
