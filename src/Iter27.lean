import Equation26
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
open scoped SchwartzMap
variable {σ ev : ℂ} {g : ℝ → ℂ}
def diffN (p : Test) : ℕ → Test
  | 0 => p
  | i+1 => (diffN p i).diff

theorem dn (p : Test) (i : ℕ) : (diffN p i).f = iteratedDeriv i p.f := by
  induction i with
  | zero => simp [diffN]
  | succ i ih => rw [diffN,Test.diff,iteratedDeriv_succ];simp [ih]

theorem dsupp (p : Test) (i : ℕ) : tsupport (iteratedDeriv i p.f) ⊆ tsupport p.f := by
  induction i with
  | zero => simp
  | succ i hi => rw [iteratedDeriv_succ];exact tsupport_deriv_subset.trans hi

theorem di (p : Test) (i : ℕ) : Integrable (fun u => ‖iteratedDeriv i p.f u‖) :=
  (dn p i) ▸ (diffN p i).int.norm

def weight (a b : ℂ) (x : ℝ) := a * Complex.exp (b*x)
theorem weight_sm (a b : ℂ) : ContDiff ℝ ∞ (weight a b) := by
  have hcast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold weight
  fun_prop

theorem pot_eq (σ : ℂ) : potential σ = weight (σ*(4*π)^2) 2 := by
  funext x
  unfold weight potential
  rw [two_mul,Complex.exp_add,Complex.ofReal_exp]
  ring

def next (σ : ℂ) (p : Test) : Test where
  f := p.diff.diff.f + p.f * potential σ
  sm := by rw [pot_eq]; exact p.diff.diff.sm.add (p.sm.mul (weight_sm _ _))
  cp := p.diff.diff.cp.add p.cp.mul_right

def steps (σ : ℂ) (p : Test) : ℕ → Test
  | 0 => p
  | n+1 => next σ (steps σ p n)

theorem step_supp (σ : ℂ) (p : Test) (n : ℕ) :
    tsupport (steps σ p n).f ⊆ tsupport p.f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [steps,next]
    exact (tsupport_add ..).trans (union_subset
      ((tsupport_deriv_subset.trans tsupport_deriv_subset).trans ih)
      ((tsupport_mul_subset_left ..).trans ih))

theorem times (p : Test) {G : ℝ → ℂ} (h : Continuous G) : Integrable (p.f * G) :=
  (p.sm.continuous.mul h).integrable_of_hasCompactSupport p.cp.mul_right

def transfer (o : Ode σ ev g) (p : Test) : Transfer o p.f (next σ p).f :=
  have h := (contDiff_infty_iff_deriv.mp p.sm).1
  have h' := (contDiff_infty_iff_deriv.mp p.diff.sm).1
  have a : Continuous g := continuous_iff_continuousAt.mpr fun x => (o.first x).continuousAt
  have b : Continuous o.dg := continuous_iff_continuousAt.mpr fun x => (o.second x).continuousAt
  have w : Continuous (potential σ) := by rw [pot_eq];exact (weight_sm _ _).continuous
  have c : Continuous o.ddg := by
    rw [show o.ddg = fun x => ev*g x - potential σ x * g x by
      funext x;linear_combination o.eq x]
    fun_prop
  { df := p.diff.f
    ddf := p.diff.diff.f
    first := fun x => (h x).hasDerivAt
    second := fun x => (h' x).hasDerivAt
    next := fun x => by simp [next,mul_comm]
    i0 := times p a
    i1 := times p.diff a
    i2 := times p.diff.diff a
    i3 := times p.diff b
    i4 := times p b
    i5 := times p c
    ip := by
      simpa only [Pi.mul_def,mul_left_comm,mul_assoc] using times p (w.mul a) }

end Spec

end Estimate
end MX19
