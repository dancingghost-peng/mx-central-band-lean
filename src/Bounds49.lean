import Ledger49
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
set_option maxHeartbeats 9000000
def ε : ℝ := 1/1000000000

structure Bounds (h X J C P U r F z b : ℝ) : Prop where
  big : 1 < h
  xp : 0 < X
  jp : 0 < J
  cp : 0 < C
  pp : 0 < P
  up : 0 < U
  rp : 0 < r
  fp : 0 < F
  tiny : logb h 2 ≤ ε
  xlo : 1 ≤ logb h X
  xhi : logb h X ≤ 1+ε
  jlo : z-2*ε ≤ logb h J
  jhi : logb h J ≤ z
  plo : 2*z-4*ε ≤ logb h P
  phi : logb h P ≤ 2*z+2*ε
  chi : logb h C ≤ b+2*z+2*ε
  uhi : logb h U ≤ z+b-1/2+10*ε
  rhi : logb h r ≤ z+b-1/2+10*ε
  fhi : logb h F ≤ z+b-1/2+z+10*ε

structure Checked (h X J C P U r F z b : ℝ) : Prop where
  base : h^(z-δ/2) ≤ J
  raw : 8*U ≤ h^(z+b-1/2+δ/2)
  rad : r ≤ h^(z+b-1/2+δ)
  det : 4*J*U ≤ h^(z+b-1/2+z+δ)
  dual : F ≤ h^(z+b-1/2+z+δ)
  main : C^2/X ≤ h^(2*(z+b-1/2+z)+2*δ)
  shift : X ≤ h^4
  small : r ≤ h^16
  mass : C^2/X ≤ h^16
  height : r*P ≤ h^16
  root : X^(7/64:ℝ) ≤ h^(13/100:ℝ)
  width : 4*F*(4*J*U) ≤ h^16
  lower : 4*r*(4*J*U) ≤ h^4
  col : (2*U)^2*(2*F) ≤ P^2
  keep : 2*(4*J*U) ≤ X
  other : 2*F ≤ X
  ramified : X^(7/64:ℝ)*(sqrt r*(2*max F (4*J*U))/P) ≤ 1

theorem check {h X J C P U r F z b t w : ℝ} (box : MX19.Box t z b w)
    (a : Bounds h X J C P U r F z b) : Checked h X J C P U r F z b := by
  obtain ⟨hh,hx,hj,hc,hp,hu,hr,hf,h₂,hxl,hxu,hjl,hju,hpl,hpu,hcu,huu,hru,hfu⟩ := a
  have hh' := zero_lt_one.trans hh
  have h₄ : logb h 4 ≤ 2*ε := by
    rw [show (4:ℝ) = 2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]; linarith
  have h₈ : logb h 8 ≤ 3*ε := by
    rw [show (8:ℝ) = 2*4 by norm_num,logb_mul (by norm_num) (by norm_num)]; linarith
  obtain ⟨hz,hfz,hf0,hfj,h4⟩ := lengths box
  have hb := box.hiK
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
end MX49
