import Main55
import ActualW55
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

variable {H i d X U j v R : ℕ} {B : ℝ} {r : ℤ}

/-- The larger side of a two-by-two split, ordered only within that side. -/
structure BBox (t z b v : ℝ) : Prop where
  total : t+z+b+v=1
  lo : 0 ≤ t
  loJ : 13/100 ≤ z
  jk : z ≤ b
  nonneg : 0 ≤ v
  side : 1/2 ≤ z+b
  high : z+b ≤ 5375/10000

theorem BBox.loK {t z b v : ℝ} (box : BBox t z b v) : 1/4 ≤ b := by
  linarith [box.side,box.jk]
theorem BBox.hiK {t z b v : ℝ} (box : BBox t z b v) : b ≤ 4075/10000 := by
  linarith [box.high,box.loJ]
theorem lengths {t z b v : ℝ} (box : BBox t z b v) :
    let f := z+b-1/2
    z ≤ 269/1000 ∧ 0 ≤ f ∧ f ≤ 375/10000 ∧ 925/10000 ≤ z-f ∧ 3*f-z ≤ -175/10000 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [box.side,box.jk,box.high,box.loJ]

/-- Only logarithmic separation from the modulus is needed. -/
structure Gap (H i d : ℕ) : Prop where
  mq : (M H i).n ≤ (Qs d).n
  rate : logScale H ^ 400 ≤ MX50.rate H i d

def Good (H i : ℕ) := ∃ x ∈ tile H (dims H i), Labels.lower H < x.prod ∧ x.prod ≤ H/2 ∧
    BBox (MX48.slope x x.u) (MX48.slope x x.j) (MX48.slope x x.k) (MX48.slope x x.v)

theorem scale_table (hi : Good H i) :
    (H:ℝ)/(logScale H)^20 ≤ 16*((M H i).n*((K H i).n*J H i:ℝ)) := by
  obtain ⟨x,hx,hg,_⟩ := hi
  have ht : x ∈ tile H (dims H i) := hx
  obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp ht
  have ht' : x.prod ≤ 16*((M H i).n*((K H i).n*J H i)) := by
    have h₁ : x.k ≤ 2*(K H i).n := (mem_Ico.mp (mem_filter.mp hk).1).2.le
    have h₂ : x.j ≤ 2*J H i := (mem_Ico.mp (mem_filter.mp hj).1).2.le
    have h₃ : x.u ≤ 2*(sizes H i).u := (mem_Ico.mp (mem_filter.mp hu).1).2.le
    have h₄ : x.v ≤ 2*(sizes H i).v := (mem_Ico.mp (mem_filter.mp hv).1).2.le
    exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄)).trans (by
      simp only [M]; apply le_of_eq; ring)
  have h : (H:ℝ)/(logScale H)^20 < x.prod := Nat.lt_of_floor_lt hg
  exact h.le.trans (by exact_mod_cast ht')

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
  Kl : b-2*ε ≤ logb H (K H i).n
  Kh : logb H (K H i).n ≤ b
  Ml : t+w-4*ε ≤ logb H (M H i).n
  Mh : logb H (M H i).n ≤ t+w
  gap : Gap H i d

theorem frame (s : Small H B) {Q : Finset ℕ} (hm : ∀ q ∈ Q, Thin H B q)
    (hq : ∀ q ∈ Q, 1 < q) (hi : Good H i) (hd : d ∈ bands Q) (hg : Gap H i d) :
    Nonempty (Frame H i d) := by
  obtain ⟨x,hx,hl,hu,hr⟩ := hi
  have ht : x ∈ tile H (dims H i) := hx
  obtain ⟨⟨ha,hv⟩,hk,hj⟩ := tile_mem.mp ht
  have hc := hr
  have h₁ := hc.total
  have h₂ := hc.lo
  have h₃ := hc.loJ
  have h₄ := hc.jk
  have h₅ := hc.nonneg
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
  refine ⟨⟨s.big,s.tinyR,s.qlog hm hq hd,_,_,_,_,hc,hju.1,hju.2,hku.1,hku.2,?_,?_,hg⟩⟩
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
end MXB72

