import Pulse59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
structure Ax where
  a : ℝ
  b : ℝ
  d : ℝ
  w : ℝ
  u : ℝ
  v : ℝ
  s : ℝ
  t : ℝ

def Ax.weight (p : Ax) (y x : ℝ) : ℂ :=
  (one.bump (p.a*y+p.b*x):ℂ)*MX49.wave p.u p.v (p.s/y) (p.t/y) x (p.w*x+p.d*y)

theorem Ax.zero (p : Ax) (y x : ℝ) (h : x ∉ Set.Icc (0:ℝ) 5) :
    p.weight y x = 0 := by
  have e : one.bump x = 0 := by
    apply one.vanishes
    simp [one,Set.mem_Icc] at *
    grind
  simp [Ax.weight,MX49.wave,densityQ,e]

def Ax.test (p : Ax) (y : ℝ) : Test where
  f := p.weight y
  sm := by
    have h : p.weight y = fun x =>
        pulse 1 (par (p.a*y) p.b (p.d*y) p.w (p.u/1) (p.v/1) (p.s/y/1) (p.t/y/1),x) :=
      funext fun x => (pulse_eq _ _ _ _ _ _ _ _ _ _ (by norm_num : (0:ℝ)<1)).symm
    rw [h]
    exact (jets.1 1).comp (contDiff_const.prodMk contDiff_id)
  cp := exists_compact_iff_hasCompactSupport.mp ⟨_,isCompact_Icc,p.zero y⟩

structure Ax.Small (p : Ax) (L : ℝ) : Prop where
  hl : 1 ≤ L
  ha : |p.a| ≤ 12
  hb : |p.b| ≤ 64
  hd : |p.d| ≤ 12
  hw : |p.w| ≤ 4
  hu : |p.u| ≤ L
  hv : |p.v| ≤ L
  hs : |p.s| ≤ L
  ht : |p.t| ≤ L

theorem test_data {p : Ax} {L y : ℝ} (s : p.Small L) (hy : 1 ≤ 2*y) (hy' : y ≤ 5) :
    PulseData (p.test y) L 1 := by
  have hl := zero_lt_one.trans_le s.hl
  have hp : 0 < y := by linarith
  have lo (u : ℝ) (h : |u| ≤ L) : |u/L| ≤ 64 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl];linarith
  have hi (u : ℝ) (h : |u| ≤ L) : |u/y/L| ≤ 64 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith
  have left (u : ℝ) (h : |u| ≤ 12) : |u*y| ≤ 64 := by
    rw [abs_mul,abs_of_pos hp];nlinarith
  refine ⟨?_,Or.inr ⟨_,par_mem (left _ s.ha) s.hb (s.hw.trans (by norm_num))
    (left _ s.hd) (lo _ s.hu) (lo _ s.hv) (hi _ s.hs) (hi _ s.ht),?_⟩⟩
  · intro x hx
    rw [mul_one]
    by_contra h
    exact hx (p.zero y x h)
  intro x
  rw [div_one,pulse_eq _ _ _ _ _ _ _ _ _ _ hl]
  rfl

end MX59
