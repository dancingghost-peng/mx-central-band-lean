import Span32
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
attribute [local irreducible] code32 origin32 key32
/-- Unit vectors, orthogonal pairs at the same holomorphic weight, and the
vanishing of the orthogonal complement in the supplied cusp spaces. -/
structure Certified32 (s : Seeds32) (Ω : Domains32) (U : CuspSpace32) : Prop where
  member : ∀ N, Squarefree N → ∀ h k i, weight32 s N h k i → s.field32 N h i ∈ U N h k
  gram : ∀ N, Squarefree N → ∀ h k i j, weight32 s N h k i → weight32 s N h k j →
    pet32 (hyp32 (Ω N)) (s.field32 N h i) (s.field32 N h j) = if i=j then 1 else 0
  total : ∀ N, Squarefree N → ∀ h k G, G ∈ U N h k →
    (∀ i, weight32 s N h k i → pet32 (hyp32 (Ω N)) (s.field32 N h i) G = 0) →
      pet32 (hyp32 (Ω N)) G G = 0

variable {s : Seeds32} {Ω : Domains32} {U : CuspSpace32}
theorem certify32 (ip : Inner32 s Ω) (sp : Span32 s Ω U) : Certified32 s Ω U where
  member _ sf _ _ _ hi := inside32 sp sf hi
  gram _ sf _ _ _ _ hi hj := real_ortho32 ip sf hi.1 hj.1
    (fun h => (hi.2 h).trans (hj.2 h).symm)
  total _ sf _ _ _ hg ho := complete32 sp sf hg ho

/-- Raw formula on the very same list as the full sieve. No dependency
on a cutoff choice for the forward trace or a previous Kuznetsov result. -/
def reverseTest32 (s : Seeds32) (N : ℕ) (sg : ℤ) : Prop :=
  ∀ H : ℝ → ℂ, (∃ p : Test, ∀ x, H (Real.exp x) = p.f x) →
    ∀ x y : ℕ, 0 < x → 0 < y →
    Limit32 (fun v : {u : Bool × ℕ // s.live32 N u.1 u.2 ∧ (u.1=false ∨ sg=1)} =>
      let g := (s.basis32 N v.val.1).modes
      let k := v.val.2
      transformD H sg v.val.1 (g.k k) (g.ν k) (if g.odd k then -1 else 1) 0 *
        (g.rho k x * star (g.rho k y)))
      (densityLine N H sg 0 x y) (geometricSide N (klSigned sg) H x y)

/-- Literature applications specialized to a given family. Certification does
not imply automorphy for arbitrary functions. The analytic theorems themselves
are external, not consequences of finite-dimensional orthogonalization. -/
structure Literature32 (s : Seeds32) (Ω : Domains32) (U : CuspSpace32) : Prop where
  dr : Certified32 s Ω U → ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N →
    ∀ h, (s.basis32 N h).modes.D47 C α
  positive : Certified32 s Ω U → ∀ N, Squarefree N → (s.basis32 N false).modes.Direct32
  inverse : Certified32 s Ω U → ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 → reverseTest32 s N sg
  weil : Weil31
  zeta : ∃ Z, lower113 Z

theorem Literature32.base (a : Literature32 s Ω U) (b : Certified32 s Ω U) : Base32 s :=
  ⟨a.dr b,a.positive b,a.weil,a.zeta⟩

def Literature32.inputs32 (a : Literature32 s Ω U) (ip : Inner32 s Ω)
    (sp : Span32 s Ω U) : Inputs31 :=
  let b := certify32 ip sp
  (a.base b).assemble (a.inverse b)

theorem inputs32_exists (ip : Inner32 s Ω) (sp : Span32 s Ω U) (a : Literature32 s Ω U) :
    ∃ i : Inputs31, i.toOriginals31.basis = s.basis32 := ⟨a.inputs32 ip sp,rfl⟩

theorem joint32 (ip : Inner32 s Ω) (sp : Span32 s Ω U) (a : Literature32 s Ω U) :
    ∃ i : Inputs31, i.toOriginals31.basis = s.basis32 ∧ Certified32 s Ω U ∧
      ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 →
        ∀ χ : ℝ → ℂ, ∀ p : Test, (∀ x, χ (Real.exp x) = p.f x) →
          ∀ x y : ℕ, 0 < x → 0 < y → ∀ t : ℝ,
          (Summable fun u : i.toOriginals31.sources.Roster N sg =>
            ‖i.toOriginals31.sources.whole χ t x y u‖) ∧
          ∀ m : DivAt N, Integrable (densityLine N χ sg t x y m) := by
  let i := a.inputs32 ip sp
  refine ⟨i,rfl,certify32 ip sp,?_⟩
  obtain ⟨Z,hz⟩ := a.zeta
  intro N sf sg hs χ p hc x y hx hy t
  exact ⟨i.toOriginals31.sources.inverse_abs32 sf hs p hc hx hy t,inv_line32 hz hs p hc hx hy t⟩

set_option maxRecDepth 26000 in
theorem basis_eight32 {seeds : Seeds32} {domains : Domains32} {spaces : CuspSpace32}
    (ip : Inner32 seeds domains) (sp : Span32 seeds domains spaces)
    (A : Literature32 seeds domains spaces) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  exact field_eight31 (A.inputs32 ip sp) heps mother g D₀ hD q₀


end Spec

end Estimate
end MX19
