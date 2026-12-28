import Checks60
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

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}
/-- Ordinary scalar spectral input of draft 58 and its arithmetic parameters. -/
structure Basis (H : ℕ) where
  L : ℝ
  η : ℝ
  one : 1 ≤ L
  cost : L ≤ (H:ℝ)^(eps/100)
  ep : 0 < η
  aux : ∀ i : s.I, ((s.selected i).B:ℝ) ≤ L
  dn : ∀ i : s.I, ∀ w ⊆ (s.selected i).mask,
    (((s.selected i).levelN w).divisors.card:ℝ) ≤ L
  da : ∀ i : s.I, ((s.selected i).A.divisors.card:ℝ) ≤ L
  dd : ∀ i : s.I, ∀ d ∈ (s.selected i).labels,
    (((s.selected i).A*d).divisors.card:ℝ) ≤ L
  ds : ∀ i : s.I, ∀ l ∈ Icc 1 ((s.selected i).cut H), (l.divisors.card:ℝ) ≤ L
  dz : ∀ i : s.I, (s.selected i).topD^η ≤ L
  df : ∀ i : s.I, ((s.selected i).cut H:ℝ)^η ≤ L
  raw : ∀ i : s.I, let v := s.selected i
    ∀ w ⊆ v.mask, ∀ (n : Bool) (j : Dy (v.cut H)),
      Raw (v.levelN w) v.B (factor w*v.P) L η (cutoff (v.ξ (MX60.base j))) (v.sg n)

def spectra (a : s.Check H Q K f z) (b : s.Basis H) (i : s.I) : Spectra H (s.selected i) where
  L := b.L
  η := b.η
  one := b.one
  cost := b.cost
  ep := b.ep
  aux := b.aux i
  dn := b.dn i
  da := b.da i
  dd := b.dd i
  ds := b.ds i
  dz := (rpow_le_rpow (s.selected i).label_band.1.le
    ((s.selected i).heightZ (s.live_props i).1) b.ep.le).trans (b.dz i)
  df := b.df i
  low := (s.selected i).fit_bottom (a.bottom i)
  high := by
    let v := s.selected i
    have h := v.heightZ (s.live_props i).1
    have hw := (s.physical a i).width
    apply v.fit_top _ hw
    apply le_trans _ (a.topSpec i)
    have := v.posY
    have := v.posC
    have := v.hb
    have hW : 0 ≤ window H := by unfold window;positivity
    change 80*π*Real.sqrt ((v.A:ℝ)*v.Z*window H/(v.C*v.B*v.Y)) ≤
      80*π*Real.sqrt ((v.A:ℝ)*v.topD*window H/(v.C*v.B*v.Y))
    gcongr
  raw := b.raw i
end Scene

end MX60
