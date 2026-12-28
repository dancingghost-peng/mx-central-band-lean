import Sample60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

abbrev T (H : ℕ) := (H:ℝ)^eps
def speed (H : ℕ) := (H:ℝ)^(1/1000000000:ℝ)
def window (H : ℕ) := (H:ℝ)^(1/100000000:ℝ)
structure Physical (H : ℕ) (s : Lane) : Prop where
  big : 0 < H
  jet : ∀ x ∈ s.E, (s.p x).Small (speed H)
  height : s.Y ≤ (H:ℝ)^2
  period : 5*s.C/s.Y ≤ (H:ℝ)^5
  width : s.Y*(s.cut H:ℝ)/s.C ≤ window H

namespace Lane
variable (s : Lane) {H k : ℕ}

theorem ratio (hk : k ∈ s.K.span) :
    1 ≤ 2*(((k*s.P:ℕ):ℝ)/s.C) ∧ ((k*s.P:ℕ):ℝ)/s.C ≤ 5 ∧
    ((k*s.P:ℕ):ℝ)/s.Y ≤ 5*s.C/s.Y := by
  have hp := s.posC
  obtain ⟨_,hl,hu⟩ := s.basic hk
  have ha : s.C ≤ 2*((k*s.P:ℕ):ℝ) := by
    rw [C,Nat.cast_mul,←mul_assoc];gcongr;exact_mod_cast hl
  have hb : ((k*s.P:ℕ):ℝ) ≤ 5*s.C := by
    rw [C,Nat.cast_mul,←mul_assoc];gcongr;exact_mod_cast hu
  rw [←mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  exact ⟨ha,hb,div_le_div_of_nonneg_right hb s.posY.le⟩

def row (a : Physical H s) {x : MX59.Pair} (hx : x ∈ s.E) (hk : k ∈ s.good) : Row H where
  k := k
  P := s.P
  B := s.B
  A := s.A
  D := s.D x
  a := s.origin
  r := s.r
  V := s.V
  u := s.u
  σ := s.σ
  Y := s.Y
  y := ((k*s.P:ℕ):ℝ)/s.C
  L := speed H
  R := s.cut H
  J := both (s.cut H)
  S := s.points k
  F := s.raw x (s.basic (mem_filter.mp hk).1).1
  p := s.p x
  hk := (s.basic (mem_filter.mp hk).1).1
  hp := s.hp
  hr := s.sep hk
  hb := Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hk).2.1.symm,s.aux⟩
  hu := s.solution
  hy := s.posY
  low := (s.ratio (mem_filter.mp hk).1).1
  high := (s.ratio (mem_filter.mp hk).1).2.1
  sm := a.jet x hx
  pos := by exact_mod_cast s.cut_pos a.big
  cut := by
    intro i hi
    rw [both,mem_Icc] at hi
    rw [←Int.cast_abs]
    exact_mod_cast (show (s.cut H:ℤ) ≤ |i| by rw [le_abs];omega)
  out := fun _ h => s.outside x k _ h
  samples := fun t _ hn => s.sample x (s.basic (mem_filter.mp hk).1).1 t hn
  height := a.height
  period := (s.ratio (mem_filter.mp hk).1).2.2.trans a.period
  speed := le_rfl
  cutoff := (mul_le_mul_of_nonneg_right (s.ratio (mem_filter.mp hk).1).2.2
    (by positivity : 0 ≤ (H:ℝ)^(2/1000000000:ℝ))).trans (Nat.le_ceil _)
end Lane

end MX60
