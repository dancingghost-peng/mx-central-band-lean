import Bins49
import Cutoff49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

open Real MX19.Bands23 MX19.Track23
open scoped SchwartzMap RealInnerProductSpace
def duals (n : ℕ) := Icc 1 (2*2^n)
theorem sides_out (n : ℕ) (x : ℤ) (hx : x ∉ sides (duals n)) : 2*(2:ℝ)^n ≤ |(x:ℝ)| := by
  have h : 2*2^n < x.natAbs := by
    by_contra! hm
    apply hx
    by_cases h : x = 0
    · simp [sides,h]
    have hu : x.natAbs ∈ duals n := mem_Icc.mpr ⟨by omega,hm⟩
    rw [sides,mem_insert,mem_union]
    right
    by_cases hp : 0 < x
    · left; exact mem_image.mpr ⟨_,hu,by omega⟩
    · right; exact mem_image.mpr ⟨_,hu,by omega⟩
  have hf : 2*(2:ℝ)^n ≤ (x.natAbs:ℝ) := by exact_mod_cast h.le
  simpa using hf
def pad : ContDiffBump (0 : Plane) := ⟨10,12,by norm_num,by norm_num⟩
def surface (c : Plane) : 𝓢(Plane,ℂ) :=
  (show HasCompactSupport (fun z : Plane => (pad (z+c):ℂ)) from
    (pad.hasCompactSupport.comp_homeomorph (Homeomorph.addRight c)).comp_left
      (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (pad.contDiff.comp (contDiff_id.add contDiff_const)))
theorem surface_cp (c : Plane) : HasCompactSupport (⇑(surface c)) :=
  (pad.hasCompactSupport.comp_homeomorph (Homeomorph.addRight c)).comp_left
    (show Complex.ofReal 0 = 0 by simp)
def move (C Y : ℝ) := pt (-log C) (-log Y)
theorem surface_one {c C y Y : ℝ} (hc : 0 < c) (hC : 0 < C) (hy : 0 < y) (hY : 0 < Y)
    (h : C ≤ 2*c ∧ c ≤ 5*C) (g : Y ≤ 2*y ∧ y ≤ 2*Y) :
    surface (move C Y) (pt (log c) (log y)) = 1 := by
  have hh {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (ha : z ≤ 2*x ∧ x ≤ 5*z) :
      (log x-log z)^2 ≤ 25 := by
    have hu := (log_band hx hz (by norm_num : (0:ℝ)<5)).mpr ⟨by linarith,ha.2⟩
    have hs := abs_le.mp (hu.trans (show log 5 ≤ 5 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]))
    nlinarith
  have h₁ := hh hc hC h
  have h₂ := hh hy hY ⟨g.1,by linarith⟩
  change ((pad (pt (log c) (log y) + move C Y)):ℂ) = 1
  rw [pad.one_of_mem_closedBall,Complex.ofReal_one]
  rw [Metric.mem_closedBall,dist_zero_right]
  change _ ≤ (10:ℝ)
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,Real.sqrt_le_left (by norm_num)]
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [pt,move]
  nlinarith
namespace Tile
variable (a : Tile H i X R U j v r e)
def C (H i j v : ℕ) := ((K H i).n:ℝ)*(j*v:ℕ)
def windows (d n : ℕ) : Windows (b:=a.strip d) (duals n) where
  pos := fun _ hl => (mem_Icc.mp hl).1
  bump m := surface (move (C H i j v) (2^m))
  cp m := surface_cp _
  real := by
    intro l hl
    have hp : 0 < j*v := by have := a.positive; omega
    change star ((phi (K H i) (j*v)).f (log (l*(j*v):ℕ))) = _
    rw [phi_value _ hp ((a.strip d).hk _ hl)]
    rw [Complex.star_def,Complex.conj_ofReal]
    exact (phi_value _ hp ((a.strip d).hk _ hl)).symm
  unity := by
    intro m l hl k hk
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hl
    have hp : 0 < j*v := by have := a.positive; omega
    have ht := (a.strip d).hk k hk
    have hy : 0 < l := (mem_Icc.mp h₀).1
    have hc := (K H i).pos
    have hu : 0 < (a.strip d).P := hp
    apply surface_one (by positivity) (by unfold C; positivity) (by positivity) (by positivity)
    · change ((K H i).n:ℝ)*(j*v:ℕ) ≤ 2*(k*(j*v):ℕ) ∧ ((k*(j*v):ℕ):ℝ) ≤ 5*((K H i).n*(j*v:ℕ):ℝ)
      obtain ⟨ha,hb⟩ := mem_Icc.mp (show k ∈ (K H i).span from hk)
      have hh := Nat.mul_le_mul_right (j*v) (show (K H i).n ≤ 2*k by omega)
      have hi := Nat.mul_le_mul_right (j*v) hb
      rw [mul_assoc] at hh hi
      exact_mod_cast And.intro hh hi
    · exact ⟨by linarith,h₂.le⟩
end Tile
end MX49
