import Clip23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

open MX ArithmeticFunction Bands23
variable {C : Finset Four} {Q : Finset ℕ}
namespace Track23
variable {b : Strip23} (t : Track23 b)

structure Windows {b : Strip23} (S : Finset ℕ) where
  pos : ∀ l ∈ S, 0 < l
  bump : ℕ → 𝓢(Plane,ℂ)
  cp : ∀ m, HasCompactSupport (⇑(bump m))
  unity : ∀ m, ∀ l ∈ shells S m, ∀ k ∈ b.K,
    bump m (pt (Real.log (k*b.P:ℕ)) (Real.log l)) = 1
  real : ∀ k ∈ b.K, star (b.φ.f (Real.log (k*b.P:ℕ))) = b.φ.f (Real.log (k*b.P:ℕ))

variable {S : Finset ℕ} (a : Bands23) (w : Windows (b:=b) S)
def src (m : ℕ) (neg : Bool) : Source23 where
  p d x := if neg then (t.a.test (t.i d) (t.i' d) x).dual else t.a.test (t.i d) (t.i' d) x
  sm d y := by
    have hc := t.a.main_sm (t.i d) (t.i' d) contDiff_id (contDiff_const (c:=y))
    cases neg
    · exact hc
    · exact Complex.conjCLE.contDiff.comp hc
  bump := w.bump m
  cp := w.cp m

def chart (m : ℕ) (neg : Bool) : Strip23 :=
  { b with
    sgn := if neg then -b.sgn else b.sgn
    S := shells S m
    Y := 2^m
    V := a.band
    src := t.src w m neg
    hl := fun l hl => w.pos l (mem_filter.mp hl).1
    unity := w.unity m }

def expand (s : Strip23) (p : ℕ) :=
  ∫ y : ℝ, ∑ q ∈ s.r.natAbs.divisors, (moebius q:ℂ) *
    ∫ z : Plane, (allowance (physical s.D (s.F y) (p+3)) p z:ℂ) *
      atom23 (q*s.P) s.X s.sgn s.D s.S (s.F y) s.A s.φ p z

theorem identify (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d) (m : ℕ) (neg : Bool) :
    t.paid a S m neg = (t.chart a w m neg).block := by
  unfold paid Strip23.block
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  simp only [Strip23.raw, Strip23.test,chart,src,orient,coeff,rawTest,Strip23.P]
  have hh := hi d hd
  rw [Nat.cast_mul] at hh
  cases neg <;> simp [neg_mul,hh,reverse_dual]

theorem all_shells (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d) (n p : ℕ) :
    total (b:=b) (t.retained a S n) =
      total (b:=b) (fun d k => t.coeff d k 0) +
      ∑ m ∈ Finset.range (n+1), (expand (t.chart a w m false) p +
        star (expand (t.chart a w m true) p)) := by
  rw [t.reassemble a S n w.pos w.real]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [t.identify a w hi m false,t.identify a w hi m true,
    Strip23.block_to_seven _ p,Strip23.block_to_seven _ p]
  rfl

def originalBlock (h : Cover C Q) (R : ℕ) (N : Finset ℕ) (W : ℕ → ℝ) :=
  total (b:=b) fun d k => cross23 h t.a.p b.X R N W b.r k b.j t.j' (t.i d) (t.i' d)
def remainder (n m : ℕ) :=
  ∑ d ∈ b.D, ∑ k ∈ b.K, if k.Coprime b.r.natAbs then
    ‖b.φ.f (Real.log (k*b.P:ℕ))‖ * t.tail n m d k else 0

theorem conversion {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n p m : ℕ) (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|) :
    ‖t.originalBlock h R N W - (total (b:=b) (fun d k => t.coeff d k 0) +
      ∑ j ∈ Finset.range (n+1), (expand (t.chart a w j false) p +
        star (expand (t.chart a w j true) p)))‖ ≤ t.remainder n m := by
  rw [← t.all_shells a w hi n p,originalBlock,total,total,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d _
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  by_cases hc : k.Coprime b.r.natAbs
  · rw [if_pos hc,if_pos hc,if_pos hc,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (t.cut sm hp hr a n m S w.pos hj d k hk hc) (norm_nonneg _)
  · simp [hc]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- All dyadic shells and both signs, with a genuine derivative tail and an
explicit second zero mode. No estimate for a whole shell is a hypothesis. -/
theorem spectral {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n p m : ℕ) (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (s : ∀ j : ℕ, j ∈ Finset.range (n+1) → ∀ neg : Bool, (t.chart a w j neg).Spectra p μ)
    (hs : ∀ j hj neg, Integrable (s j hj neg).price) :
    ‖t.originalBlock h R N W‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
       ∑ j ∈ (Finset.range (n+1)).attach,
         ((∫ y : ℝ, (s j.val j.property false).price y) +
          (∫ y : ℝ, (s j.val j.property true).price y))) := by
  have ht := t.conversion a w sm hp hr hi n p m hj
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ht ?_)
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  rw [← sum_attach]
  apply sum_le_sum
  intro j _
  apply (norm_add_le _ _).trans
  rw [norm_star]
  have he (neg : Bool) : ‖expand (t.chart a w j.val neg) p‖ ≤
      ∫ y : ℝ, (s j.val j.property neg).price y := by
    rw [show expand (t.chart a w j.val neg) p = (t.chart a w j.val neg).block from
      ((t.chart a w j.val neg).block_to_seven p).symm]
    exact (s j.val j.property neg).bound (hs _ _ _)
  exact add_le_add (he false) (he true)
end Track23
end MX19
