import Expansion26
import Complement26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {N : ℕ} {hol : Bool} {sgn : ℤ} {χ : ℝ → ℂ}

/-- Same newvector shell at every old index. -/
structure NewShell (q j : ℕ) (hol : Bool) (ε K B W : ℝ) where
  d : FourierBasis q j hol K ε
  parity : ℕ → ℝ
  sign : ∀ i ∈ d.f.I, parity i = 1 ∨ parity i = -1
  weil : ∀ x c : ℕ, 0 < x → 0 < c → q ∣ c →
    ‖classic q x x c‖ ≤ W * c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd x : ℝ)
  forward : hol = false → Trace314 d.f d.ν (4*2^j)
  mellin : ℂ → ℂ
  smooth : ContDiff ℝ ∞ (logKernel (4*2^j))
  mg : MellinData (logKernel (4*2^j)) mellin (B*((2:ℝ)^j)^184)

def NewShell.level (a : NewShell q j hol ε K B W) : Level q j hol ε K B W where
  d := a.d.basis
  parity := a.parity
  sign := a.sign
  weil := a.weil
  forward e := (a.forward e).forward
  mellin := a.mellin
  smooth := a.smooth
  mg := a.mg

structure Literature (N : ℕ) (ε K B W : ℝ) where
  hk : 0 ≤ K
  he : 0 < ε
  atLevel : ∀ q : ℕ, q ∣ N → ∀ j hol, NewShell q j hol ε K B W
  old : ∀ i : Disc N,
    BM (atLevel (qNew i) (q_dvd i) i.1 i.2.2).d.f (oldM i) (price K ε (oldM i))
  zeta : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)

def Literature.lib (a : Literature N ε K B W) : Library N ε K B W where
  hk := a.hk
  he := a.he
  atLevel q h j hol := (a.atLevel q h j hol).level
  old := a.old
  zeta := a.zeta

set_option maxRecDepth 14000 in
theorem eight {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hR : 0 ≤ R₀) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Literature (s*P) ε K B W)
    (_raw : InverseBK a.lib sgn cutoff)
    (_disc : ∀ t i, ∀ k ∈ (a.lib.level i).d.f.I,
      Wave (slack ε H) (spread ε β H) (exceptional Y Z R₀) t i.1 (a.lib.discTest cutoff sgn i t k))
    (_line : ∀ t u, Wave (slack ε H) (spread ε β H) (exceptional Y Z R₀) t (boxJ u)
      (transformE cutoff sgn t u)),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀) := by
  filter_upwards [fromBK heps hb mother g K B W hk hw jp ig] with H h
  intro X P s r sgn D S Y Z R₀ φ v l cutoff hR ax hv loc hφ a raw disc cont
  exact h v l cutoff hR ax hv loc hφ a.lib raw disc cont

end Spec

end Estimate
end MX19
