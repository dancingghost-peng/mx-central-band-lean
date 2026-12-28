import Drift49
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

variable {H i d X U j v R : ℕ} {B : ℝ} {r : ℤ}
structure Frame (H i d : ℕ) where
  big : 4 ≤ H
  tiny : logb H 2 ≤ ε
  q : 1/2-2*ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*ε
  t : ℝ
  z : ℝ
  b : ℝ
  w : ℝ
  box : MX19.Box t z b w
  Jl : z-2*ε ≤ logb H (J H i)
  Jh : logb H (J H i) ≤ z
  Kl : b-2*ε ≤ logb H (K H i).n
  Kh : logb H (K H i).n ≤ b
  Ml : t+w-4*ε ≤ logb H (M H i).n
  Mh : logb H (M H i).n ≤ t+w

theorem frame (s : Small H B) {Q : Finset ℕ} (hm : ∀ q ∈ Q, Thin H B q)
    (hq : ∀ q ∈ Q, 1 < q) (hi : i ∈ indices H) (hd : d ∈ bands Q) :
    Nonempty (Frame H i d) := by
  obtain ⟨x,hx,hl,hu,hr⟩ := witness hi
  have ht : x ∈ tile H (dims H i) := hx
  obtain ⟨⟨ha,hv⟩,hk,hj⟩ := tile_mem.mp ht
  obtain ⟨hc,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hr
  have step {a l : ℕ} (h : a ∈ roughAxis H l (2*l)) (hz : 0 ≤ MX48.slope x a)
      (hz' : MX48.slope x a ≤ 1) :
      MX48.slope x a-2*ε ≤ logb H l ∧ logb H l ≤ MX48.slope x a := by
    obtain ⟨hj,hk⟩ := mem_Ico.mp (mem_filter.mp h).1
    exact s.drift hl hu (by omega) hj hk hz hz'
  have hju := step (a:=x.j) (l:=J H i) hj (by linarith) (by linarith)
  have hku := step (a:=x.k) (l:=(K H i).n) hk (by linarith) (by linarith)
  have hau := step (a:=x.u) (l:=(sizes H i).u) ha (by linarith [hc.lo]) (by linarith)
  have hvu := step (a:=x.v) (l:=(sizes H i).v) hv (by linarith) (by linarith)
  have hp : 0 < (sizes H i).u := by simp only [sizes,MX48.low,MX48.row]; positivity
  have hp' : 0 < (sizes H i).v := by simp only [sizes,MX48.low,MX48.row]; positivity
  refine ⟨⟨s.big,s.tinyR,s.qlog hm hq hd,_,_,_,_,hc,hju.1,hju.2,hku.1,hku.2,?_,?_⟩⟩
  all_goals
    rw [M]
    dsimp only
    rw [Nat.cast_mul,logb_mul (by positivity) (by positivity)]
    linarith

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
  · have he := s.Mh
    have ht := s.box.total
    exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<(M H i).n)
      (by positivity : (0:ℝ)<(Qs d).n)).mp (by unfold ε at *; linarith)
end Frame
end MX49
