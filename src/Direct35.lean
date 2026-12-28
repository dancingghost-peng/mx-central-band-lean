import Same35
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
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

structure Family35 (s : Seeds32) (U : CuspSpace32) : Prop where
  fresh : Fresh33 s U
  hecke : ∀ {q}, Squarefree q → ∀ {h f}, keep32 s q h f →
    GoodEigen33 q ((s q h).F f) ((s q h).L f)
  orth : ∀ {q}, Squarefree q → ∀ {h k f g}, rightWeight32 s q h k f →
    rightWeight32 s q h k g → f ≠ g →
    pet32 (μ33 q) ((s q h).F f) ((s q h).F g) = 0

variable {s : Seeds32}

theorem cross35 (a : Forms33 U phase33) (b : Family35 s U)
    (sf : Squarefree n) {q r : ℕ} (hq : q ∣ n) (hr : r ∣ n) {f g : ℕ}
    (hf : rightWeight32 s q h k f) (hg : rightWeight32 s r h k g) (ne : (q,f) ≠ (r,g)) :
    Separate32 (μ33 n) (n/q) (n/r) ((s q h).F f) ((s r h).F g) := by
  have sq := sf.squarefree_of_dvd hq
  have sr := sf.squarefree_of_dvd hr
  have u := (b.fresh.prim sq hf).1
  have v := (b.fresh.prim sr hg).1
  constructor
  · intro d hd e he
    exact (int33 _ _ _).mpr (a.int sf (old_at33 a sf hq u (Nat.dvd_of_mem_divisors hd))
      (old_at33 a sf hr v (Nat.dvd_of_mem_divisors he)))
  intro d hd e he
  have i := Nat.dvd_of_mem_divisors hd
  have j := Nat.dvd_of_mem_divisors he
  by_cases eq : q = r
  · subst r
    exact sameAt35 a sf hq u v (b.hecke sq hf.1) (b.hecke sq hg.1)
      (b.orth sq hf hg (fun e => ne (by rw [e]))) i j
  exact diff35 a sf hq hr (b.fresh.prim sq hf) (b.fresh.prim sr hg) i j eq

theorem inner35 (a : Forms33 U phase33) (b : Family35 s U) :
    Inner32 s Ω33 where
  unit _ sf _ _ hf := b.fresh.norm sf hf
  cover q _ sf h f hf := mass33 a (b.fresh.prim (left33 sf)
    (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩)).1 sf
  hecke q _ sf h f hf := same33 a (b.fresh.prim (left33 sf)
    (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩)).1
      (b.hecke (left33 sf) hf) sf
  cross _ sf q _ hq hr h f _ hf hg eq ne :=
    cross35 a b sf hq hr
      (show rightWeight32 s q h ((s q h).k f) f from ⟨hf,fun _ => rfl⟩)
      ⟨hg,fun u => (eq u).symm⟩ ne

theorem inputs35 (a : Cusp33 U) (b : Family35 s U) : Inner32 s Ω33 ∧ Span32 s Ω33 U :=
  ⟨inner35 a.forms b,span33 a.forms (fresh33 a.forms b.fresh)⟩

theorem Spectrum34.family (S : Spectrum34 U) (C : Charts34 S) : Family35 (S.seeds C) U where
  fresh := S.fresh C
  hecke sf _ _ t := S.primes C sf t
  orth := by
    intro q sf h k f g hf hg ne
    obtain ⟨x,rfl,hx⟩ := S.listed C hf
    obtain ⟨y,rfl,hy⟩ := S.listed C hg
    rw [S.fcode C sf,S.fcode C sf]
    exact S.ortho sf x y k hx hy (fun e => ne (by rw [e]))

set_option maxRecDepth 26000 in
theorem direct_eight35 {R : Ambient33}
    (a : Regular33 R) (V : Resolution34 (atLevel33 R))
    (C : Charts34 (V.spectrum a))
    (A : Literature32 ((V.spectrum a).seeds C) Ω33 (atLevel33 R)) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  have t := inputs35 (cusp33 a) ((V.spectrum a).family C)
  exact basis_eight32 t.1 t.2 A heps mother g D₀ hD q₀

end Spec

end Estimate
end MX19
