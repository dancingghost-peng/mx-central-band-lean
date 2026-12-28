import Continue27
import Select27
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
open Set
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {N : ℕ} {hol : Bool} {sgn : ℤ} {χ : ℝ → ℂ}

/-- Same newvector shell at every old index. -/
structure Bare (q j : ℕ) (hol : Bool) (ε K W : ℝ) where
  d : FourierBasis q j hol K ε
  parity : ℕ → ℝ
  sign : ∀ i ∈ d.f.I, parity i = 1 ∨ parity i = -1
  weil : ∀ x c : ℕ, 0 < x → 0 < c → q ∣ c →
    ‖classic q x x c‖ ≤ W * c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd x : ℝ)
  forward : hol = false → Trace314 d.f d.ν (4*2^j)

def Bare.mkShell (b : Bare q j hol ε K W) {G : ℝ} (st : Stirling G) (bk : BK65) :
    NewShell q j hol ε K (chargeM G) W where
  d := b.d
  parity := b.parity
  sign := b.sign
  weil := b.weil
  forward := b.forward
  mellin := symbolM (4*2^j)
  smooth := (bk _ (shellT j) (first_kind (shellT j))).smooth
  mg := actualMellin st bk j

structure BasisPack (N : ℕ) (ε K W : ℝ) where
  hk : 0 ≤ K
  he : 0 < ε
  atLevel : ∀ q : ℕ, q ∣ N → ∀ j hol, Bare q j hol ε K W
  old : ∀ i : Disc N,
    BM (atLevel (qNew i) (q_dvd i) i.1 i.2.2).d.f (oldM i) (price K ε (oldM i))
  zeta : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)

def BasisPack.attach (a : BasisPack N ε K W) {G : ℝ} (st : Stirling G) (bk : BK65) :
    Literature N ε K (chargeM G) W where
  hk := a.hk
  he := a.he
  atLevel q h j hol := (a.atLevel q h j hol).mkShell st bk
  old := a.old
  zeta := a.zeta

set_option maxRecDepth 14000 in
theorem final_eight {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : Stirling G) (origin : Positive65) (sp : Formulae (delta (ε/3))) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach st (from_positive st origin)).lib sgn cutoff)
    (_grade : Graded (a.attach st (from_positive st origin)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hr'⟩ := uniform_ratio (delta_pos he)
  have hcp : 0 ≤ maxPrice C := le_max_of_le_left (by positivity)
  filter_upwards [equation8 heps mother g K (chargeM G) W hk hw actualPoisson gaussian27,
    prepared he hcp hD q₀] with H h pr
  intro X P s r sgn D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hφ a raw grade p fit tr cut
  let b : Prepared p cutoff (delta (ε/3)) C (slack (ε/3) H) (spread (ε/3) 0 H)
      (exceptional Y Z ((K₀*P)^2/X)) :=
    ⟨delta_pos he,min_le_left ..,hC,hr',pr fit tr,cut,sp⟩
  exact h v l cutoff hx hj hJ hr hR ax hv loc hφ (a.attach st (from_positive st origin)) raw
    (b.disc (a.attach st (from_positive st origin)).lib grade raw.sign) (b.line raw.sign)

end Spec

end Estimate
end MX19
