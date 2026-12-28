import Bridge61
import Frame57
open Finset
noncomputable section
namespace MX63
open Filter MX61 MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60 MX58
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

open Real MX57

/-- Only the positive lengths are shared with the analytic scene.
There is no fictitious extra rough number on the long side. -/
structure Shape where
  k : MX48.Scale
  j : ℕ
  m : MX48.Scale
  jp : 0 < j

def Shape.n (i : Shape) : MX48.Scale := ⟨i.k.n*i.j, Nat.mul_pos i.k.pos i.jp⟩
def freq (H : ℕ) (i : Shape) (d : ℕ) := ⌊(Qs d).n*(H:ℝ)^MX49.α/i.m.n⌋₊
def FloorOK (H : ℕ) (i : Shape) := (H:ℝ)/(logScale H)^20 ≤ 16*(i.m.n*(i.k.n*i.j:ℝ))
variable {H d X : ℕ} {i : Shape}

structure Frame (H : ℕ) (i : Shape) (d : ℕ) where
  big : 4 ≤ H
  tiny : logb H 2 ≤ MX49.ε
  q : 1/2-2*MX49.ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*MX49.ε
  t : ℝ
  z : ℝ
  b : ℝ
  w : ℝ
  box : TBox t z b w
  Jl : z-2*MX49.ε ≤ logb H (i.j)
  Jh : logb H (i.j) ≤ z
  Kl : b-4*MX49.ε ≤ logb H (i.k).n
  Kh : logb H (i.k).n ≤ b+MX49.ε
  vol : i.m.n*i.n.n ≤ H
  Ml : t+w-4*MX49.ε ≤ logb H (i.m).n
  Mh : logb H (i.m).n ≤ t+w


namespace Frame
variable (s : Frame H i d)
include s
theorem h : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := s.big; omega)
theorem jp : 0 < i.j := by
  by_contra! hu
  have hl := s.Jl
  rw [Nat.eq_zero_of_le_zero hu,Nat.cast_zero,logb_zero] at hl
  have := s.box.loJ
  unfold MX49.ε at hl
  linarith
theorem location :
    4 ≤ (Qs d).n ∧ 8*i.n.n ≤ ⌊MX48.cut H⌋₊ * (Qs d).n ∧ (i.m).n ≤ (Qs d).n := by
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (i.m).pos
  have hj := s.jp
  have hk := (i.k).pos
  have hq := (Qs d).pos
  have hu : logb H 4 ≤ 2*MX49.ε := by
    rw [show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  have hv : logb H 8 ≤ 3*MX49.ε := by
    rw [show (8:ℝ)=2*4 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  obtain ⟨_,hf,hg,_,_⟩ := lengths s.box
  have hq₀ := s.q.1
  refine ⟨?_,?_,?_⟩
  · have ht : (4:ℝ) ≤ (Qs d).n := (logb_le_logb hh (by norm_num) (by positivity)).mp
      (by unfold MX49.ε at *; linarith)
    exact_mod_cast ht
  · have hs' : 2*(8:ℝ)*(i.n).n / (Qs d).n ≤ MX48.cut H := by
      rw [show (i.n).n = (i.k).n * i.j from rfl,Nat.cast_mul,MX48.cut,
        ← logb_le_iff_le_rpow hh (by positivity),logb_div (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity)]
      have := s.Jh
      have := s.Kh
      have := s.tiny
      unfold MX49.ε at *
      linarith
    have hcut : 1 ≤ MX48.cut H := one_le_rpow hh.le (by norm_num)
    have hu' : MX48.cut H ≤ 2*(⌊MX48.cut H⌋₊:ℝ) := by
      have hu'' : (1:ℝ) ≤ ⌊MX48.cut H⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hcut
      linarith [Nat.lt_floor_add_one (MX48.cut H)]
    rw [div_le_iff₀ (by positivity)] at hs'

    exact_mod_cast (show 8*((i.n).n:ℝ) ≤ (⌊MX48.cut H⌋₊:ℝ)*(Qs d).n by
      linarith [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) (Qs d).n)])
  · have he := s.Mh
    have ht := s.box.total
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(i.m).n)
      (by positivity : (0:ℝ)<(Qs d).n)).mp (by unfold MX49.ε at *; linarith)
end Frame

open MX19.Bands23 MX19.Track23
namespace Frame
variable (s : Frame H i d)
include s

theorem first_info :
    let U := freq H i d
    0 < U ∧ (U:ℝ)*(i.m).n ≤ (Qs d).n*(H:ℝ)^MX49.α ∧
    logb H U ≤ s.z+s.b-1/2+10*MX49.ε ∧ U ≤ ⌊MX48.cut H⌋₊ ∧ 2*U < i.j := by
  intro U
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (i.m).pos
  have hq := (Qs d).pos
  have hj := s.jp
  have h₁ : 0 < U := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr s.location.2.2).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hh.le (by unfold MX49.α; norm_num)))
  have h₂ : (U:ℝ)*(i.m).n ≤ (Qs d).n*(H:ℝ)^MX49.α :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₃ : logb H U ≤ s.z+s.b-1/2+10*MX49.ε := by
    rw [← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_rpow hp hh.ne'] at h₂
    have := s.q.2
    have := s.Ml
    have := s.box.total
    unfold MX49.ε MX49.α at *
    linarith
  obtain ⟨_,_,h₄,h₅,_⟩ := lengths s.box
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · apply Nat.le_floor
    rw [MX48.cut,← logb_le_iff_le_rpow hh (by positivity)]
    unfold MX49.ε at *
    linarith
  · have h₆ : 2*(U:ℝ) < i.j := by
      by_contra! h
      have ht := logb_le_logb_of_le hh (by positivity) h
      rw [logb_mul (by norm_num) (by positivity)] at ht
      have := s.Jl
      have := s.tiny
      unfold MX49.ε at *
      linarith
    exact_mod_cast h₆

end Frame


theorem Jle (f : Frame H i d) : i.j ≤ H := by
  have := f.jp
  have hh := f.h
  have hp := zero_lt_one.trans hh
  exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)< i.j) hp).mp
    (by rw [logb_self_eq_one hh]; linarith [f.Jh,(lengths f.box).1])

theorem volume (f : Frame H i d) : i.m.n*i.n.n ≤ H := f.vol
end MX63
