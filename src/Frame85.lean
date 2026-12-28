import Protect84
import SquareB72
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

-- The two half-boxes have a larger rounding interval on K than FrameB72.
open MXB72 (BBox Gap lengths)
variable {H i d X U j v R : ℕ} {B : ℝ} {r : ℤ}
structure Frame (H i d : ℕ) where
  big : 4 ≤ H
  tiny : logb H 2 ≤ ε
  q : 1/2-2*ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*ε
  t : ℝ
  z : ℝ
  b : ℝ
  w : ℝ
  box : BBox t z b w
  Jl : z-2*ε ≤ logb H (J H i)
  Jh : logb H (J H i) ≤ z
  Kl : b-4*ε ≤ logb H (K H i).n
  Kh : logb H (K H i).n ≤ b+ε
  Ml : t+w-4*ε ≤ logb H (M H i).n
  Mh : logb H (M H i).n ≤ t+w
  gap : Gap H i d

namespace Frame
variable (s : Frame H i d)
include s
theorem h : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := s.big; omega)
theorem jp : 0 < J H i := by
  by_contra! hu
  have hl := s.Jl
  rw [Nat.eq_zero_of_le_zero hu,Nat.cast_zero,logb_zero] at hl
  have := s.box.loJ
  unfold ε at hl
  linarith
theorem location :
    4 ≤ (Qs d).n ∧ narrow H i d ∧ (M H i).n ≤ (Qs d).n := by
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hj := s.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hu : logb H 4 ≤ 2*ε := by
    rw [show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  have hv : logb H 8 ≤ 3*ε := by
    rw [show (8:ℝ)=2*4 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  obtain ⟨_,hf,hg,_,_⟩ := lengths s.box
  have hq₀ := s.q.1
  refine ⟨?_,?_,?_⟩
  · have ht : (4:ℝ) ≤ (Qs d).n := (logb_le_logb hh (by norm_num) (by positivity)).mp
      (by unfold ε at *; linarith)
    exact_mod_cast ht
  · have hs' : 2*(8:ℝ)*(N H i).n / (Qs d).n ≤ MX48.cut H := by
      rw [show (N H i).n = (K H i).n * J H i from rfl,Nat.cast_mul,MX48.cut,
        ← logb_le_iff_le_rpow hh (by positivity),logb_div (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity)]
      have := s.Jh
      have := s.Kh
      have := s.tiny
      unfold ε at *
      linarith
    have hcut : 1 ≤ MX48.cut H := one_le_rpow hh.le (by norm_num)
    have hu' : MX48.cut H ≤ 2*(⌊MX48.cut H⌋₊:ℝ) := by
      have hu'' : (1:ℝ) ≤ ⌊MX48.cut H⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hcut
      linarith [Nat.lt_floor_add_one (MX48.cut H)]
    rw [div_le_iff₀ (by positivity)] at hs'
    unfold narrow
    exact_mod_cast (show 8*((N H i).n:ℝ) ≤ (⌊MX48.cut H⌋₊:ℝ)*(Qs d).n by
      linarith [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) (Qs d).n)])
  · exact s.gap.mq
end Frame

open MX19.Estimate.Spec MX19.Bands23 MX19.Track23
namespace Frame
variable (s : Frame H i d)
include s

theorem first_info :
    let U := firstCut H i d
    0 < U ∧ (U:ℝ)*(M H i).n ≤ (Qs d).n*(H:ℝ)^α ∧
    logb H U ≤ s.z+s.b-1/2+10*ε ∧ U ≤ ⌊MX48.cut H⌋₊ ∧ 2*U < J H i := by
  intro U
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (M H i).pos
  have hq := (Qs d).pos
  have hj := s.jp
  have h₁ : 0 < U := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr s.location.2.2).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hh.le (by unfold α; norm_num)))
  have h₂ : (U:ℝ)*(M H i).n ≤ (Qs d).n*(H:ℝ)^α :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₃ : logb H U ≤ s.z+s.b-1/2+10*ε := by
    rw [← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_rpow hp hh.ne'] at h₂
    have := s.q.2
    have := s.Ml
    have := s.box.total
    unfold ε α at *
    linarith
  obtain ⟨_,_,h₄,h₅,_⟩ := lengths s.box
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · apply Nat.le_floor
    rw [MX48.cut,← logb_le_iff_le_rpow hh (by positivity)]
    unfold ε at *
    linarith
  · have h₆ : 2*(U:ℝ) < J H i := by
      by_contra! h
      have ht := logb_le_logb_of_le hh (by positivity) h
      rw [logb_mul (by norm_num) (by positivity)] at ht
      have := s.Jl
      have := s.tiny
      unfold ε at *
      linarith
    exact_mod_cast h₆

end Frame
end MX85

