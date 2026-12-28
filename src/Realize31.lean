import Satake31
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

open scoped Topology
namespace Surface31
variable {q : ℕ} {h : Bool} (s : Surface31 q h)
def modes : Modes31 q h where
  live := s.live
  fresh := s.fresh
  k := s.k
  ν := s.ν
  mode i := extract31 h (s.k i) (s.ν i) (s.F i)
  eig := s.L
  odd := s.odd
  admissible := s.admissible
  finite := s.finite

theorem physical (i : ℕ) (hi : s.live i) :
    Physical31 h (s.k i) (s.ν i) (s.F i) (s.modes.mode i) where
  periodic := s.periodic i hi
  cont := s.cont i hi
  positive n hn t ht := by
    obtain ⟨c,hc⟩ := s.separation i hi n hn
    have eq : s.modes.mode i n = c := extract31_spec (s.admissible i hi) hc
    rw [hc t ht,eq]

theorem newData : s.modes.NewData where
  one i hi hf := (s.euler i hi hf).lambda_one31
  relation i hi hf := s.law i hi hf
  localSat i hi hf := (s.euler i hi hf).good_prime31
  point i hi hf := (s.euler i hi hf).global_bound31
  modes i hi hf n hn := by
    have f := s.physical i hi
    obtain ⟨t,ht,hne⟩ := shape31_some (s.admissible i hi)
    apply mul_right_cancel₀ hne
    rw [← f.positive n hn t ht, s.eigen i hi hf n hn t ht, f.positive 1 one_pos t ht]
    change _ = s.modes.mode i 1 * (s.L i n:ℂ) * _
    ring
end Surface31

structure Originals31 where
  basis : ∀ q h, Surface31 q h
  drappeau : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ q, Squarefree q →
    ∀ h, (basis q h).modes.D47 C α
  kuznetsov : ∀ q, Squarefree q → (basis q false).modes.BK314
  weil : Weil31
  zeta : ∃ Z, lower113 Z

namespace Originals31
variable (a : Originals31)
def sources : Sources31 where
  atQ q h := (a.basis q h).modes
  new q _ h := (a.basis q h).newData
  drappeau := a.drappeau
  kuznetsov := a.kuznetsov
  weil := a.weil
  zeta := a.zeta

def fields : a.sources.Waves where
  funs q h := (a.basis q h).F
  realize q _ h := (a.basis q h).physical

def basisPack31 {N : ℕ} {ε K : ℝ} (b : a.sources.Budget ε K) (sg : ℤ) (sf : Squarefree N) :
    BasisPack N ε K 1 := a.sources.build31 b sg sf

include a in
theorem basisPack31_exists {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N, Squarefree N → Nonempty (BasisPack N ε K 1) := by
  obtain ⟨K,b⟩ := a.sources.uniform31 he
  exact ⟨K,b.hk,fun _ sf => ⟨a.basisPack31 b 1 sf⟩⟩
end Originals31

structure Inputs31 extends Originals31 where
  old : ∀ N, Squarefree N → Sources31.OldSpace toOriginals31.fields N
  inverse : ∀ N, Squarefree N → ∀ sg : ℤ, sg=1 ∨ sg= -1 → toOriginals31.sources.BK319 N sg

def Inputs31.spectral (a : Inputs31) : Spectral31 where
  toSources31 := a.toOriginals31.sources
  matchOld N sf sg _ := (a.old N sf).match31 sf sg
  inverse := a.inverse

set_option maxRecDepth 24000 in
theorem field_eight31 (A : Inputs31) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z := by
  exact spectral_eight31 A.spectral heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
