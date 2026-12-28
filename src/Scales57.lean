import Pay57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX19.Bands23 MX19.Track23 MX49.Tile
variable {H i d X j v R U n W D : ℕ} {r : ℤ} {e : ℤ × ℕ}
theorem check57 {h X J C P U r F z b t w : ℝ} (box : SpecBox t z b w)
    (a : Bounds h X J C P U r F z b) : Checked h X J C P U r F z b := by
  obtain ⟨hh,hx,hj,hc,hp,hu,hr,hf,h₂,hxl,hxu,hjl,hju,hpl,hpu,hcu,huu,hru,hfu⟩ := a
  have hh' := zero_lt_one.trans hh
  have h₄ : logb h 4 ≤ 2*ε := by
    rw [show (4:ℝ) = 2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]; linarith
  have h₈ : logb h 8 ≤ 3*ε := by
    rw [show (8:ℝ) = 2*4 by norm_num,logb_mul (by norm_num) (by norm_num)]; linarith
  obtain ⟨hz,hfz,hf0,hfj,h4⟩ := lengths box.toTBox
  have hb := box.ram
  unfold SpecSide at hb
  have hz' := box.loJ
  have hmax : logb h (max F (4*J*U)) ≤ z+b-1/2+z+12*ε := by
    rcases max_choice F (4*J*U) with hg|hg
    · rw [hg]; unfold ε at *; linarith
    · rw [hg,logb_mul (by positivity) hu.ne',logb_mul (by norm_num) hj.ne']; linarith
  constructor
  all_goals
    try rw [sqrt_eq_rpow]
    rw [← logb_le_logb hh (by positivity) (by positivity)]
    simp (disch := positivity) only [logb_mul,logb_div,logb_pow,logb_rpow_eq_mul_logb_of_pos,
      logb_self_eq_one hh,logb_one, mul_one]
    norm_num only [Nat.cast_ofNat]
    unfold ε at *
    try unfold δ
    linarith
structure Scales57 (H i X d U j v n : ℕ) (r : ℤ) (b : ℝ) where
  hi : Good H i
  hh : 2 ≤ H
  hx : 0 < X
  hX : (X:ℝ) ≤ 2*H
  first : (U:ℝ)*(M H i).n ≤ (Qs d).n*(H:ℝ)^α
  second : (2:ℝ)^n*(Qs d).n ≤ C H i j v*(H:ℝ)^β
  t : ℝ
  z : ℝ
  w : ℝ
  box : SpecBox t z b w
  base : (H:ℝ)^(z-δ/2) ≤ J H i
  raw : 8*(U:ℝ) ≤ (H:ℝ)^(z+b-1/2+δ/2)
  rad : (r.natAbs:ℝ) ≤ (H:ℝ)^(z+b-1/2+δ)
  det : 4*(J H i:ℝ)*U ≤ (H:ℝ)^(z+b-1/2+z+δ)
  dual : (2:ℝ)^n ≤ (H:ℝ)^(z+b-1/2+z+δ)
  main : (C H i j v)^2/X ≤ (H:ℝ)^(2*(z+b-1/2+z)+2*δ)
  shift : X ≤ H^4
  small : r.natAbs ≤ H^16
  mass : (C H i j v)^2/X ≤ (H:ℝ)^16
  height : r.natAbs*(j*v) ≤ H^16
  root : ram X ≤ MX48.cut H
  width : 4*(2:ℝ)^n*(4*J H i*U) ≤ (H:ℝ)^16
  lower : 4*(r.natAbs:ℝ)*(4*J H i*U) ≤ (H:ℝ)^4
  col : (2*(U:ℝ))^2*(2*2^n) ≤ ((j*v:ℕ):ℝ)^2
  keep : 2*(4*J H i*U) ≤ X
  other : 2*2^n ≤ X
  ramified : ram X*(sqrt r.natAbs*(2*max ((2:ℝ)^n) (4*J H i*U))/(j*v:ℕ)) ≤ 1

namespace Frame
variable (s : Frame H i d)
include s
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
      have := s.box.rule.1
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
def full (hi : Good H i) (hc' : SpecSide s.z s.b) (hx : H ≤ X) (hX : X < 2*H)
    (a : Pair H i X R (firstCut H i d) j v r) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    Scales57 H i X d (firstCut H i d) j v (nextCut H i d j v) r s.b := by
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hx' : 0 < X := by have := s.big; omega
  have hX' : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
  have hj := s.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hn := (N H i).pos
  have hu := a.rpos
  have hj' : 0 < j := by have := a.left.big; omega
  have hv : 0 < v := by have := a.right.big; omega
  obtain ⟨hU,hA,hB,_⟩ := s.first_info
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := s.supports a
  have ha : 1 ≤ logb H X := by
    rw [← logb_self_eq_one hh]
    exact logb_le_logb_of_le hh hp (by exact_mod_cast hx)
  have hb : logb H X ≤ 1+ε := by
    have ht := logb_le_logb_of_le hh (by positivity) hX'
    rw [logb_mul (by norm_num) hp.ne',logb_self_eq_one hh] at ht
    linarith [s.tiny]
  have hc : logb H r.natAbs ≤ s.z+s.b-1/2+10*ε := by
    have ht : (r.natAbs:ℝ)*(Qs d).n ≤ 8*(N H i).n := by exact_mod_cast hr
    rw [show (N H i).n = (K H i).n * J H i from rfl,Nat.cast_mul,
      ← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      show (8:ℝ) = 2^3 by norm_num,logb_pow] at ht
    push_cast at ht
    have := s.Jh
    have := s.Kh
    have := s.tiny
    have := s.q.1
    unfold ε at *
    linarith
  have h := check57 ⟨s.box,hc'⟩ (h:=(H:ℝ)) (X:=(X:ℝ)) (J:=J H i) (C:=C H i j v)
      (P:=((j*v:ℕ):ℝ)) (U:=firstCut H i d) (r:=r.natAbs) (F:=(2:ℝ)^(nextCut H i d j v))
      ⟨hh,by positivity,by positivity,by unfold C; positivity,by positivity,by positivity,
      by positivity,by positivity,s.tiny,ha,hb,s.Jl,s.Jh,h₁,h₂,h₃,hB,hc,h₅⟩
  exact ⟨hi,by have := s.big; omega,hx',hX',hA,h₄,s.t,s.z,s.w,⟨s.box,hc'⟩,h.base,h.raw,h.rad,
    h.det,h.dual,h.main,by exact_mod_cast h.shift,by exact_mod_cast h.small,h.mass,
    by exact_mod_cast h.height,h.root,h.width,h.lower,h.col,by exact_mod_cast h.keep,
    by exact_mod_cast h.other,h.ramified⟩
end Frame

variable {b : ℝ}
theorem tags_bound (p : Pair H i X R U j v r) (h : Scales57 H i X d U j v n r b) :
    (tags U j v).card ≤ 2*(Nat.log 2 X+1) := by
  have ht : tags U j v ⊆ ({1,-1} : Finset ℤ) ×ˢ Finset.range (Nat.log 2 X+1) := by
    intro e he
    let a : Tile H i X R U j v r e := ⟨p,he⟩
    have hu := a.cap
    have hx := h.keep
    have hp : 2^e.2 ≤ X := by omega
    exact mem_product.mpr ⟨by simpa using a.sign,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hp))⟩
  apply (card_le_card ht).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (by decide)

theorem cut_pair (p : Pair H i X R (firstCut H i d) j v r)
    (h : Scales57 H i X d (firstCut H i d) j v (nextCut H i d j v) r b) :
    (Qs d).n*(H:ℝ)^α/(M H i).n < (firstCut H i d:ℝ)+1 ∧
    C H i j v*(H:ℝ)^β/(Qs d).n < 2*(2:ℝ)^nextCut H i d j v ∧
    nextCut H i d j v ≤ Nat.log 2 X := by
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hj : 0 < j := by have := p.left.big; omega
  have hv : 0 < v := by have := p.right.big; omega
  have hh := h.hh
  refine ⟨Nat.lt_floor_add_one _,?_,Nat.le_log_of_pow_le (by decide)
    (by have := h.other; omega)⟩
  let c := C H i j v*(H:ℝ)^β/(Qs d).n
  have hc : 0 < c := by unfold c C; positivity
  have hn : logb 2 c < (nextCut H i d j v:ℝ)+1 := Nat.lt_floor_add_one _
  have hx := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hn
  rw [rpow_logb (by norm_num) (by norm_num) hc,rpow_add (by norm_num),rpow_one,
    rpow_natCast,mul_comm] at hx
  exact hx

end MX57
