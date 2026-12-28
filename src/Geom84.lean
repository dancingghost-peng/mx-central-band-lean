import Bill84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

open MX19.Estimate.Spec MX19.Bands23 MX19.Track23
structure Geom84 (H : ℕ) (i : Ax × Bool) (d : ℕ) where
  z : ℝ
  b : ℝ
  w : ℝ
  data : MX83.Lengths H i.1 i.2 d z b w
  vol : MX83.size3 i.1 i.2 ≤ H
  lower : (H:ℝ)/logScale H^20 < 16 * (MX83.size3 i.1 i.2:ℝ)
  room : Room H

def cutoff84 (H : ℕ) (i : Ax × Bool) (d : ℕ) :=
  ⌊(Qs d).n*(H:ℝ)^α/(ms i.1).n⌋₊
def modes84 (H : ℕ) (i : Ax × Bool) (d : ℕ) := (frequencies (cutoff84 H i d)).erase 0
theorem mode84 {h : ℤ} (hh : h ∈ modes84 H i d) :
    0 < h.natAbs ∧ h.natAbs ≤ cutoff84 H i d := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hh
  have := mem_Icc.mp hm
  omega

namespace Geom84
variable (s : Geom84 H i d)
abbrev big := s.data.big
abbrev tiny := s.data.tiny
abbrev box := s.data.box
include s
theorem h : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := s.big;omega)
theorem jp : 0 < MX83.jBase i.1 := MX84.jp _
theorem qmin : 4 ≤ (Qs d).n := by
  have hh := s.h
  have hu : logb H 4 ≤ 2*ε := by
    rw [show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  have hq := (Qs d).pos
  have hq₀ := s.data.q.1
  have ht : (4:ℝ) ≤ (Qs d).n := (logb_le_logb hh (by norm_num) (by positivity)).mp
    (by unfold ε at *; linarith)
  exact_mod_cast ht

theorem first_info :
    let U := cutoff84 H i d
    0 < U ∧ (U:ℝ)*(ms i.1).n ≤ (Qs d).n*(H:ℝ)^α ∧
    logb H U ≤ s.z+s.b-1/2+10*ε ∧ U ≤ ⌊MX48.cut H⌋₊ ∧ 2*U < MX83.jBase i.1 := by
  intro U
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hq := (Qs d).pos
  have hj := s.jp
  have h₁ : 0 < U := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr s.data.mq).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hh.le (by unfold α; norm_num)))
  have h₂ : (U:ℝ)*(ms i.1).n ≤ (Qs d).n*(H:ℝ)^α :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₃ : logb H U ≤ s.z+s.b-1/2+10*ε := by
    rw [← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_rpow hp hh.ne'] at h₂
    have := s.data.q.2
    have : s.w-2*ε ≤ logb H (ms i.1).n := s.data.Ml
    have := s.box.total
    unfold ε α at *
    linarith
  obtain ⟨_,_,h₄,h₅,_⟩ := MXB72.lengths s.box
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · apply Nat.le_floor
    rw [MX48.cut,← logb_le_iff_le_rpow hh (by positivity)]
    unfold ε at *
    linarith
  · have h₆ : 2*(U:ℝ) < MX83.jBase i.1 := by
      by_contra! h
      have ht := logb_le_logb_of_le hh (by positivity) h
      rw [logb_mul (by norm_num) (by positivity)] at ht
      have := s.data.Jl
      have := s.tiny
      unfold ε at *
      linarith
    exact_mod_cast h₆


end Geom84

end MX84

