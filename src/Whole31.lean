import Match31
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

def mod31 (p : Test) (t : ℝ) : Test where
  f u := p.f u * (𝐞 (-(t*u)):ℂ)
  sm := by
    have h := p.sm
    simp only [Real.fourierChar_apply]
    have hcast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  cp := p.cp.mul_right

theorem shifted31 {χ : ℝ → ℂ} (p : Test) (hc : ∀ x, χ (Real.exp x) = p.f x)
    (t u : ℝ) : shiftTest χ t (Real.exp u) = (mod31 p t).f u := by
  rw [shiftTest,hc,Real.log_exp];rfl

theorem shift031 (χ : ℝ → ℂ) : shiftTest χ 0 = χ := by
  funext x;simp [shiftTest]

theorem tf31 (χ : ℝ → ℂ) (t : ℝ) (J : ℝ → ℂ) :
    transform (shiftTest χ t) 0 J = transform χ t J := by
  rw [transform,shift031,transform]

theorem term31 {N : ℕ} {w : DivAt N → ℝ → ℂ} (hw : ∀ m u, ‖w m u‖ = 1)
    (h : ℂ → ℂ) (m : DivAt N) (x y : ℕ) (u : ℝ) :
    eTerm31 w h m x y u = h u * unitLine N m u x * star (unitLine N m u y) := by
  have ht : ((Real.sqrt (2*π):ℂ))^2 = 2*π := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];push_cast;rfl
  have hn := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [eTerm31,phase_drop _ _ _ _ (hw m u),rawLine_eq31,rawLine_eq31,star_mul',
    show star (↑(Real.sqrt (2*π)):ℂ) = (↑(Real.sqrt (2*π)):ℂ) by simp]
  field_simp
  linear_combination (h u * unitLine N m u x * star (unitLine N m u y)) * ht

namespace Sources31
variable (a : Sources31) {N : ℕ} {ε K : ℝ} {sg : ℤ}

/-- Uncut formula on the full spectral enumeration, no height or oldform
indices, for unmodulated tests smooth and compact in log coordinates. -/
def BK319 (N : ℕ) (sg : ℤ) : Prop :=
  ∃ w : DivAt N → ℝ → ℂ, (∀ m u, ‖w m u‖ = 1) ∧
  ∀ H : ℝ → ℂ, (∃ p : Test, ∀ x, H (Real.exp x) = p.f x) →
    ∀ x y : ℕ, 0 < x → 0 < y →
    HasSum (fun v : a.Roster N sg => a.whole H 0 x y v)
      (geometricSide N (klSigned sg) H x y -
       ∑ m : DivAt N, ∫ u, eTerm31 w (fun z => transform H 0 (waveKernel sg z)) m x y u)

theorem reorganize31 (b : a.Budget ε K) (sf : Squarefree N)
    (m : a.Match N sg) (χ : ℝ → ℂ) (t : ℝ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    {r : ℂ} (hs : HasSum (fun u : a.Roster N sg => a.whole χ t x y u) r) :
    HasSum ((a.books31 b sg sf).discrete χ sg t x y) r := by
  have d := m.enum.hasSum_iff.mpr hs
  have g := (a.ungroup sg).hasSum_iff.mpr d
  apply g.sigma
  intro i
  rw [Library.discrete,← Finset.sum_attach]
  convert! hasSum_fintype _ using 1
  apply Finset.sum_congr rfl
  intro k _
  exact (a.group_atom31 b sf m χ t hx hy i k).symm

theorem inverse31 (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
    (raw : a.BK319 N sg) {χ : ℝ → ℂ} (p : Test) (hc : ∀ x, χ (Real.exp x) = p.f x)
    (t : ℝ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    geometricSide N (klSigned sg) (shiftTest χ t) x y =
      (∑' i : Disc N, (a.books31 b sg sf).discrete χ sg t x y i) +
      ∑ m : DivAt N, ∫ u, densityLine N χ sg t x y m u := by
  obtain ⟨w,hw,fr⟩ := raw
  have hs := fr (shiftTest χ t) ⟨mod31 p t,shifted31 p hc t⟩ x y hx hy
  have hg (u : a.Roster N sg) : a.whole (shiftTest χ t) 0 x y u = a.whole χ t x y u := by
    unfold whole transformD;simp_rw [tf31]
  simp_rw [hg,term31 hw,tf31] at hs
  exact (eq_add_of_sub_eq (a.reorganize31 b sf m χ t hx hy hs).tsum_eq.symm)

def corrected31 (b : a.Budget ε K) (sf : Squarefree N) (m : a.Match N sg)
    (raw : a.BK319 N sg) (hs : sg=1 ∨ sg= -1)
    {χ : ℝ → ℂ} (p : Test) (hc : ∀ x, χ (Real.exp x) = p.f x) :
    Corrected (a.books31 b sg sf) sg χ where
  sign := hs
  absent e i hi := by subst sg;exact a.absent31 b sf i hi
  grouped c m t x y := if c=1 then densityLine N χ sg t x y m else 0
  phase _ _ := 1
  unit _ _ := norm_one
  trivial t x y _ _ m u := by simp [densityLine]
  meas t x y _ _ m := by rw [if_pos rfl];exact line_meas31 p hc sg t x y m
  formula t x y hx hy := by
    rw [a.inverse31 b sf m raw p hc t hx hy]
    simp [channels_one sf]

end Sources31

/-- The only spectral inputs are at the level of individual modes and
the original full-spectrum formulae. This is a conditional theorem. -/
structure Spectral31 extends Sources31 where
  matchOld : ∀ N, Squarefree N → ∀ sg : ℤ, sg=1 ∨ sg= -1 → toSources31.Match N sg
  inverse : ∀ N, Squarefree N → ∀ sg : ℤ, sg=1 ∨ sg= -1 → toSources31.BK319 N sg

set_option maxRecDepth 24000 in
theorem spectral_eight31 (A : Spectral31) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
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
  have he : 0 < ε/3 := by positivity
  let a := A.toSources31
  obtain ⟨K,b⟩ := a.uniform31 he
  filter_upwards [complete_eight heps mother g K 1 D₀ (zero_le_one.trans b.hk) zero_le_one hD q₀]
    with H h
  intro X P s r sg D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hm hs p fit tr cut
  let m := A.matchOld _ ax.sf sg hs
  exact h v l cutoff hx hj hJ hr hR ax hv loc hm (a.build31 b sg ax.sf)
    (a.corrected31 b ax.sf m (A.inverse _ ax.sf sg hs) hs p cut)
    (a.grades31 b sg ax.sf) p fit tr cut

end Spec

end Estimate
end MX19
