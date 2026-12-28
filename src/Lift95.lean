import Arch95
import Full95
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

/-- All twists, not just a nonvanishing assertion at one point. -/
structure Component where
  d : ℕ
  μ : Fin d → ℂ
  small : d ≤ 5
  rank_one : d = 1 → ∀ i, (μ i).re = 0
  unitary : ∀ i, (μ i).re < 1/2
  L : Twists
  analytic : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ ψ : Char45 q, ψ.Even → ψ.IsPrimitive →
    Nonempty (Completion μ (L q ψ))
  average : 2 ≤ d → Moment d L

theorem common_zero (r : Component) (i : Fin r.d) {β : ℝ} (e : (β:ℂ) = r.μ i + r.μ i) :
    ∀ᶠ Q in atTop, first r.L Q β = 0 := by
  obtain ⟨m,h⟩ := eventually_atTop.1 r.analytic
  filter_upwards [eventually_ge_atTop m] with Q t
  apply Finset.sum_eq_zero
  intro q b
  obtain ⟨j,p⟩ := Finset.mem_filter.mp b
  let _ : Fact q.Prime := ⟨p⟩
  apply Finset.sum_eq_zero
  intro χ u
  obtain ⟨a⟩ := h q (t.trans (Finset.mem_Icc.mp j).1) p (χ^2) (square_even χ)
    (primitive45 (Finset.mem_filter.mp u).2)
  rw [e]
  exact trivial_zero a i

theorem exponent_lt (d : ℕ) (k : d ≤ 5) {β : ℝ} (b : 7/8 < β) (u : β < 1) :
    exponent d β < 2 := by
  have p : (d:ℝ) ≤ 5 := by exact_mod_cast k
  have h : ((d:ℝ)*(d+1)/2+1)/2 ≤ 8 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  unfold exponent
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr u.le)]

theorem forbid (r : Component) (i : Fin r.d) {β : ℝ} (e : (β:ℂ) = r.μ i + r.μ i) :
    β ≤ 7/8 := by
  by_contra! b
  have h := congrArg Complex.re e
  simp only [Complex.ofReal_re, Complex.add_re] at h
  have u : β < 1 := by linarith [r.unitary i]
  have j : 2 ≤ r.d := by
    by_contra! z
    have a : r.d = 1 := by have := i.isLt;omega
    linarith [r.rank_one a i]
  have v := exponent_lt _ r.small b u
  let ε := (2 - exponent r.d β)/2
  obtain ⟨C,c,m⟩ := r.average j β (by linarith) u ε (by unfold ε;linarith)
  have w := exceeds (a:=exponent r.d β+ε) (by unfold ε; linarith) c
  obtain ⟨Q,p,q,z⟩ := (m.and (w.and (common_zero r i e))).exists
  rw [z,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs] at p
  exact (not_lt.mpr ((le_abs_self _).trans p)) q

/-- The parameters of the fourth transfer for a weight-zero component.
The common sign character occurs four times, hence is trivial. -/
def symFourth (t : ℝ) (j : Fin 5) : ℂ := ((4-2*(j.val:ℝ))*t : ℝ)

def Fourth : Prop :=
  ∀ {n l f}, Squarefree n → Exceptional n l f → ZeroModes n f →
    ∃ (m : ℕ) (r : Fin m → Component) (e : Fin 5 ≃ Σ k, Fin (r k).d),
      ∀ j : Fin 5, (r (e j).1).μ (e j).2 = symFourth (Real.sqrt (1/4-l)) j

theorem ks_cusp (a : Fourth) (sf : Squarefree n) (h : Exceptional n l f)
    (v : ZeroModes n f) : 975/4096 ≤ l := by
  obtain ⟨m,r,g,u⟩ := a sf h v
  have e : 8*Real.sqrt (1/4-l) ≤ 7/8 := by
    apply forbid (r (g 0).1) (g 0).2
    rw [u 0];norm_num [symFourth];ring
  have z := Real.sq_sqrt (sub_nonneg.mpr h.2.2.2.2.2.2.le)
  nlinarith [Real.sqrt_nonneg (1/4-l)]

theorem kim_independent (s : Scattering) (a : Fourth) : Kim43 := by
  intro n sf l f g m c d e p
  by_cases q : l < 1/4
  · have h : Exceptional n l f := ⟨g,m,c,d,e,p,q⟩
    exact ks_cusp a sf h (no_residual s sf h)
  linarith
end MX95
