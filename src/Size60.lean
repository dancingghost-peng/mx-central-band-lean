import Plane60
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

namespace Lane
variable (s : Lane)
def ξ (F : ℝ) := center58 s.A s.Z F s.K s.P s.B
def levelN (w : Finset ℕ) := s.B*(factor w*s.P)
theorem xi_mono {a b : ℝ} (he : a ≤ b) : s.ξ a ≤ s.ξ b := by
  have hz := s.label_band.1
  unfold ξ center58 MX58.base; gcongr
theorem xi_pos {a : ℝ} (ha : 0 < a) : 0 < s.ξ a := by
  have := s.label_band.1
  have := s.K.pos
  have := s.hp
  have := s.ha
  have := s.hb
  unfold ξ center58 MX58.base; positivity
end Lane

structure Spectra (H : ℕ) (s : Lane) where
  L : ℝ
  η : ℝ
  one : 1 ≤ L
  cost : L ≤ (H:ℝ)^(eps/100)
  ep : 0 < η
  aux : (s.B:ℝ) ≤ L
  dn : ∀ w ⊆ s.mask, ((s.levelN w).divisors.card:ℝ) ≤ L
  da : (s.A.divisors.card:ℝ) ≤ L
  dd : ∀ d ∈ s.labels, ((s.A*d).divisors.card:ℝ) ≤ L
  ds : ∀ l ∈ Icc 1 (s.cut H), (l.divisors.card:ℝ) ≤ L
  dz : s.Z^η ≤ L
  df : (s.cut H:ℝ)^η ≤ L
  low : ((s.ξ (1/2))^2)⁻¹ ≤ (H:ℝ)^16
  high : 80*π*s.ξ (s.cut H) ≤ slack eps H
  raw : ∀ w ⊆ s.mask, ∀ (n : Bool) (i : Dy (s.cut H)),
    Raw (s.levelN w) s.B (factor w*s.P) L η (cutoff (s.ξ (MX60.base i))) (s.sg n)

namespace Lane
variable (s : Lane) {H : ℕ}
def box (a : Spectra H s) (hh : 0 < H) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) : Box H eps where
  N := s.levelN w
  B := s.B
  W := factor w*s.P
  P := s.P
  A := s.A
  K := s.K
  Z := s.Z
  F := MX60.base i
  L := a.L
  η := a.η
  sg := s.sg n
  D := s.labels
  S := band (s.cut H) i
  C := s.mods
  a := s.a
  b := s.e
  j := s.j
  U := s.U
  z := ⌈s.Z⌉₊
  E := s.E
  raw := a.raw _ hw n i
  size := ⟨s.level hw,s.label_band,band_ok _ _,a.one,a.aux,a.dn _ hw,a.da,a.dd,
    fun l hl => a.ds l (mem_filter.mp hl).1,a.ep,a.dz,
    (Real.rpow_le_rpow (band_ok (s.cut H) i).1.le (top_base (s.cut_pos hh) i) a.ep.le).trans a.df⟩
  cost := a.cost
  low := by
    have h := s.xi_pos (by norm_num : (0:ℝ) < 1/2)
    apply le_trans _ a.low
    exact inv_anti₀ (by positivity : 0 < s.ξ (1/2)^2)
      (pow_le_pow_left₀ h.le (s.xi_mono (base_half i)) 2)
  high := (mul_le_mul_of_nonneg_left (s.xi_mono (top_base (s.cut_pos hh) i)) (by positivity :
    0 ≤ 80*π)).trans a.high
  sign := by unfold sg;cases n <;> cases s.flip <;> simp [direction]
  pl := s.plane
  out := fun _ hc hp hd => s.miss hc hp hd
end Lane

end MX60
