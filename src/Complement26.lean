import End26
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
variable {q : ℕ} {f : Forms q} {ν : ℕ → ℝ} {T : ℝ}

/-- All remaining Maaß vectors, indexed by natural numbers, together with
one Lebesgue line for each divisor. Density is in the columns. -/
abbrev Rest (q : ℕ) := ℕ ⊕ (DivAt q × ℝ)
def vertical (m : DivAt q) (u : ℝ) : Rest q := .inr (m,u)
def mix (q : ℕ) : Measure (Rest q) :=
  (Measure.count : Measure ℕ).map Sum.inl + ∑ m : DivAt q, volume.map (vertical m)

theorem mix_int (F : Rest q → ℂ) (ha : Summable (fun i => ‖F (.inl i)‖))
    (hb : ∀ m, Integrable (fun u => F (vertical m u))) :
    Integrable F (mix q) ∧
    (∫ x, F x ∂mix q) = (∑' i, F (.inl i)) + ∑ m : DivAt q, ∫ u, F (vertical m u) := by
  have el : MeasurableEmbedding (Sum.inl : ℕ → Rest q) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ _ => by simp⟩
  have er (m : DivAt q) : MeasurableEmbedding (vertical m) := by
    have h : MeasurableEmbedding (Sum.inr : (DivAt q × ℝ) → Rest q) :=
      ⟨Sum.inr_injective,measurable_inr,fun _ h => by simpa⟩
    exact h.comp (measurableEmbedding_prodMk_left m)
  have h : Integrable F ((Measure.count : Measure ℕ).map Sum.inl) :=
    el.integrable_map_iff.mpr (integrable_count_iff.mpr ha)
  have g (m : DivAt q) (_ : m ∈ univ) : Integrable F (volume.map (vertical m)) :=
    (er m).integrable_map_iff.mpr (hb m)
  have h' := integrable_finsetSum_measure.mpr g
  refine ⟨integrable_add_measure.mpr ⟨h,h'⟩,?_⟩
  rw [mix,integral_add_measure h h',integral_finsetSum_measure g,el.integral_map]
  congr 1
  · have hi : Integrable (fun i => F (.inl i)) (Measure.count : Measure ℕ) :=
      integrable_count_iff.mpr ha
    rw [integral_countable hi]
    simp [Measure.real]
  · exact sum_congr rfl (fun m _ => (er m).integral_map F)

def rankOne (T e : ℝ) (a : ℕ → ℂ) (x y : ℕ) :=
  (spectralTest T e:ℂ) * (a x * star (a y))

/-- Pointwise forward trace formula. Only the diagonal needs a
convergence input, at the level of the original spectral sums. -/
structure Trace314 (f : Forms q) (ν : ℕ → ℝ) (T : ℝ) where
  param : ℕ → ℝ
  rho : ℕ → ℕ → ℂ
  lb : ∀ k, -(7/64)^2 ≤ param k
  atom : ∀ x, 0 < x → Summable fun k => ‖rankOne T (param k) (rho k) x x‖
  line : ∀ x, 0 < x → ∀ m : DivAt q,
    Integrable fun u => rankOne T (u^2) (unitLine q m u) x x
  meas : ∀ x y, 0 < x → 0 < y → ∀ m : DivAt q,
    AEStronglyMeasurable (fun u => rankOne T (u^2) (unitLine q m u) x y) volume
  formula : ∀ x y, 0 < x → 0 < y →
    selected f ν T x y + ((∑' k, rankOne T (param k) (rho k) x y) +
       ∑ m : DivAt q, ∫ u, rankOne T (u^2) (unitLine q m u) x y) =
      ((if x=y then diagonalT T else 0:ℝ):ℂ) + geometricSide q (classic q) (kernelT T) x y

theorem entry_diag (T e : ℝ) (a : ℕ → ℂ) (x y : ℕ) :
    ‖rankOne T e a x y‖ ≤ ‖rankOne T e a x x‖ + ‖rankOne T e a y y‖ := by
  simp only [rankOne,norm_mul,norm_star,← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a x‖ - ‖a y‖)]) (norm_nonneg _)

namespace Trace314
variable (b : Trace314 f ν T)
def eigen : Rest q → ℝ := Sum.elim b.param (fun z => z.2^2)
def coeff : Rest q → ℕ → ℂ := Sum.elim b.rho (fun z => unitLine q z.1 z.2)

theorem convert (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun z => rankOne T (b.eigen z) (b.coeff z) x y) (mix q) ∧
    (∫ z, rankOne T (b.eigen z) (b.coeff z) x y ∂mix q) =
      (∑' k, rankOne T (b.param k) (b.rho k) x y) +
       ∑ m : DivAt q, ∫ u, rankOne T (u^2) (unitLine q m u) x y := by
  apply mix_int
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => entry_diag T (b.param i) (b.rho i) x y) ((b.atom x hx).add (b.atom y hy))
  · intro m
    apply ((b.line x hx m).norm.add (b.line y hy m).norm).mono' (b.meas x y hx hy m)
    filter_upwards with u
    exact entry_diag T (u^2) (unitLine q m u) x y

def forward : ForwardBK f ν T where
  Ω := Rest q
  μ := mix q
  eig := b.eigen
  u := b.coeff
  lower z := by
    cases z with
    | inl k => exact b.lb k
    | inr z => change -(7/64:ℝ)^2 ≤ z.2^2; nlinarith [sq_nonneg z.2]
  int x y hx hy := (b.convert x y hx hy).1
  bk314 x y hx hy := (congrArg (selected f ν T x y + ·)
    (b.convert x y hx hy).2).trans (b.formula x y hx hy)
end Trace314
end Spec

end Estimate
end MX19
