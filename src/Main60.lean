import Lengths60
import Basis60
import Closure60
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

def assemble (a : s.Check H Q K f z) (l : s.Counts H z) (b : s.Basis H)
    (ha : Q*K=(H:ℝ)^(1+f-z)) (hr : Range59 f z) (hu : f ≤ 12/100)
    (hz : z ≤ 1) (hk : (H:ℝ)^(26/100:ℝ) ≤ K) : Tape H Q K f z s.I where
  s := s.selected
  phys := s.physical a
  spec := s.spectra a b
  len := fun i => s.lengths a i (s.spectra a b i)
  hh := a.hh
  hp := a.hp
  hk := a.hk
  axis := ha
  room := hr
  upper := hu
  lower := hk
  zmax := hz
  tags := s.count l

theorem assembled (a : s.Check H Q K f z) (l : s.Counts H z) (b : s.Basis H)
    (ha : Q*K=(H:ℝ)^(1+f-z)) (hr : Range59 f z) (hu : f ≤ 12/100)
    (hz : z ≤ 1) (hk : (H:ℝ)^(26/100:ℝ) ≤ K) :
    (s.assemble a l b ha hr hu hz hk).sum=s.expanded := s.table_eq _ rfl

end Scene
theorem main60 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (s : Scene),
      s.Check H Q K f z → s.Counts H z → s.Basis H →
      Q*K=(H:ℝ)^(1+f-z) → Range59 f z → f ≤ 12/100 → z ≤ 1 →
      (H:ℝ)^(26/100:ℝ) ≤ K →
      ‖s.expanded‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := tape_bound
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H hh
  intro Q K f z s a l b ha hr hu hz hk
  rw [←s.assembled a l b ha hr hu hz hk]
  exact hh _

end MX60
