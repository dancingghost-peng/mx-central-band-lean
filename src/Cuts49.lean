import Frame49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
open Tile
variable {H i d X U j v R : ℕ} {B : ℝ} {r : ℤ}
def firstCut (H i d : ℕ) := ⌊(Qs d).n*(H:ℝ)^α/(M H i).n⌋₊
def nextCut (H i d j v : ℕ) := ⌊logb 2 (C H i j v*(H:ℝ)^β/(Qs d).n)⌋₊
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

theorem supports (a : Pair H i X R U j v r) :
    let p := ((j*v:ℕ):ℝ)
    let c := C H i j v
    2*s.z-4*ε ≤ logb H p ∧ logb H p ≤ 2*s.z+2*ε ∧
    logb H c ≤ s.b+2*s.z+2*ε ∧
    (2:ℝ)^(nextCut H i d j v)*(Qs d).n ≤ c*(H:ℝ)^β ∧
    logb H ((2:ℝ)^(nextCut H i d j v)) ≤ s.z+s.b-1/2+s.z+10*ε := by
  intro P c
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hj := s.jp
  have axis {l : ℕ} (ha : Axes H i X l) :
      s.z-2*ε ≤ logb H l ∧ logb H l ≤ s.z+ε := by
    have hl : 0 < l := by have := ha.big; omega
    have ht : (l:ℝ) ≤ 2*J H i := by exact_mod_cast ha.span.2.2.le
    have hu := logb_le_logb_of_le hh (by positivity) ht
    rw [logb_mul (by norm_num) (by positivity)] at hu
    exact ⟨s.Jl.trans (logb_le_logb_of_le hh (by positivity) (by exact_mod_cast ha.span.2.1)),
      by linarith [s.tiny,s.Jh]⟩
  have hv := axis a.right
  have hu := axis a.left
  have hj' : 0 < j := by have := a.left.big; omega
  have hv' : 0 < v := by have := a.right.big; omega
  have hP : 0 < P := by unfold P; positivity
  have hc : 0 < c := by unfold c C; positivity
  have hl : logb H P = logb H j + logb H v := by
    unfold P; rw [Nat.cast_mul,logb_mul (by positivity) (by positivity)]
  have hm : logb H c = logb H (K H i).n + logb H P :=
    logb_mul (by positivity) hP.ne'
  have hn : logb H c ≤ s.b+2*s.z+2*ε := by linarith [s.Kh]
  have hcap : (2:ℝ)^(nextCut H i d j v)*(Qs d).n ≤ c*(H:ℝ)^β := by
    have hpos : 1 ≤ c*(H:ℝ)^β/(Qs d).n := by
      rw [le_div_iff₀ (by positivity),one_mul,← logb_le_logb hh (by positivity) (by positivity),
        logb_mul hc.ne' (by positivity),logb_rpow hp hh.ne']
      have := s.Kl
      have := s.q.2
      have := s.box.loJ
      have := s.box.loK
      unfold β ε at *
      linarith
    rw [← le_div_iff₀ (by positivity),← Real.rpow_natCast,← le_logb_iff_rpow_le
      (by norm_num : (1:ℝ)<2) (by positivity)]
    exact Nat.floor_le (logb_nonneg (by norm_num) hpos)
  refine ⟨by linarith,by linarith,hn,hcap,?_⟩
  rw [← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_mul hc.ne' (by positivity),logb_rpow hp hh.ne'] at hcap
  have := s.q.1
  unfold ε β at *
  linarith
end Frame
end MX49
