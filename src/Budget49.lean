import Ceiling49
import Shape49
import Sheets49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real

def ready (H : ℕ) := (80*π)^2*128*(logScale H)^20*((H:ℝ)^α * (H:ℝ)^β) ≤
  (slack (δ/3) H)^2

open Tile
structure Lengths (H i X d U j v n : ℕ) (r : ℤ) (b : ℝ) where
  hi : i ∈ indices H
  hh : 2 ≤ H
  hx : 0 < X
  hX : (X:ℝ) ≤ 2*H
  first : (U:ℝ)*(M H i).n ≤ (Qs d).n*(H:ℝ)^α
  second : (2:ℝ)^n*(Qs d).n ≤ C H i j v*(H:ℝ)^β
  t : ℝ
  z : ℝ
  w : ℝ
  box : MX19.Box t z b w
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

namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}
include a
theorem cpos : 0 < C H i j v := by
  have := a.positive
  have := (K H i).pos
  unfold C
  positivity
theorem capR : (2:ℝ)^e.2 ≤ 4*(J H i:ℝ)*U := by exact_mod_cast a.cap
theorem fit (p : Lengths H i X d U j v n r b) (h : ready H) (hm : m ≤ n) :
    let Z := (2:ℝ)^e.2
    let Y := (2:ℝ)^m
    let c := C H i j v
    Fit (mask (center X Z Y c)) H (δ/3) 400 ((c^2/X)/(Z*Y)) := by
  intro Z Y c
  have hx := p.hx
  have hc : 0 < c := a.cpos
  have hz : 0 < Z := by unfold Z; positivity
  have hy : 0 < Y := by unfold Y; positivity
  apply fit_real (by unfold center; positivity)
  · rw [center,div_pow,sq_sqrt (by positivity)]
    field_simp
  · exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_le_pow₀ (by norm_num)))).trans p.mass
  · have hj := a.Jpos
    have hm' := (M H i).pos
    have hk := (K H i).pos
    have hq := (Qs d).pos
    have hp : 0 < j*v := by have := a.positive; omega
    exact actual_max (M:=(M H i).n) (K:=(K H i).n) (J:=J H i) (P:=(j*v:ℕ))
      (Q:=(Qs d).n) p.hh h (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) hy hz p.hX (scale_table p.hi) p.first
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
        (Nat.cast_nonneg _)).trans p.second) a.capR (by exact_mod_cast a.Jbound)

def locate (p : Lengths H i X d U j v n r b) (s : ℕ)
    {l u : ℕ} (hl : l ∈ dets U j v e) (hu : u ∈ shells (duals n) m) :
    Localisation (s*(j*v)) (X*l) u (phi (K H i) (j*v))
      (cutoff (center X (2^e.2) (2^m) (C H i j v))) := by
  obtain ⟨ht,ha,hb,_⟩ := a.bounds hl
  obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hu
  have hx := p.hx
  have hy : 0 < u := (mem_Icc.mp hm).1
  have hp : 0 < j*v := by have := a.positive; omega
  have h₃ : (2:ℝ)^e.2 ≤ l := by exact_mod_cast ha
  have h₄ : (l:ℝ) ≤ 2*2^e.2 := by exact_mod_cast hb.le
  have hc := a.cpos
  apply localize (by positivity) hy _ _ hp _ (by unfold center; positivity)
  all_goals
    rw [center,show ((K H i).n:ℝ)*(j*v:ℕ) = C H i j v from rfl,div_mul_cancel₀ _ hc.ne',
      Nat.cast_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  · have hg := mul_le_mul_of_nonneg_left (mul_le_mul h₃ (show (2:ℝ)^m ≤ 2*u by linarith)
      (by positivity) (by positivity)) (Nat.cast_nonneg X : (0:ℝ) ≤ X)
    linarith [show (0:ℝ) ≤ X*l*u by positivity]
  · have hg := mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₂.le (by positivity) (by positivity))
      (Nat.cast_nonneg X : (0:ℝ) ≤ X)
    linarith
end Tile
end MX49
