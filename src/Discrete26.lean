import Unit26
import EisInt26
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

variable {N : ℕ} {U : ℝ} {a : Atlas N ε K B W} {b : Budget H U L} {he : 0 ≤ E}

variable {hol : Bool} (o : Cusp q R M j hol ε K B W)
def localPay (q R M x y : ℕ) (hol : Bool) (K ε A : ℝ) :=
  A * fixedCost q R M x hol K ε * fixedCost q R M y hol K ε * (32*K*(1+1/(q:ℝ)))
theorem fixed_nn (q R M n : ℕ) (hol : Bool) (hk : 0 ≤ K) :
    0 ≤ fixedCost q R M n hol K ε := by
  apply sum_nonneg
  intro i _
  have := amp_nn (n/i) hol
  unfold price
  positivity

theorem fixed_entry {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (one : ∀ i ∈ o.f.I, o.f.eig i 1 = 1)
    {A : ℝ} (nn : 0 ≤ A)
    (wave : ∀ i ∈ o.f.I, ‖o.h t i‖ ≤ A / ((2:ℝ)^j)^204) :
    ‖block o.f R M o.old.xi (o.h t) x y‖ ≤
    localPay q R M x y hol K ε A * (1/4:ℝ)^j := by
  have hk := o.ls.hk
  have p := fixed_nn (ε:=ε) q R M x hol hk
  have p' := fixed_nn (ε:=ε) q R M y hol hk
  let D := A / ((2:ℝ)^j)^204 * fixedCost q R M x hol K ε * fixedCost q R M y hol K ε
  have hd : 0 ≤ D := by unfold D;positivity
  have hn : 0 ≤ localPay q R M x y hol K ε A := by unfold localPay; positivity
  apply le_trans _ (high j hn)
  apply le_trans (b:=D * (∑ i ∈ o.f.I, ‖o.f.a i‖^2))
  · rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul,norm_mul,norm_star]
    apply (mul_le_mul (wave i hi)
      (mul_le_mul (co_bound o hx i hi) (co_bound o hy i hi) (norm_nonneg _)
        ((norm_nonneg _).trans (co_bound o hx i hi))) (by positivity) (by positivity)).trans
    exact le_of_eq (by unfold D;ring)
  apply (mul_le_mul_of_nonneg_left (first_column o one) hd).trans
  exact le_of_eq (by unfold localPay D;ring)

instance finPair (n : ℕ) : Fintype (PairAt n) :=
  Fintype.ofInjective (fun i => (⟨i.val,i.property.1⟩ : ↥(n.divisors ×ˢ n.divisors)))
    (fun _ _ e => Subtype.ext (congrArg (fun k : ↥(n.divisors ×ˢ n.divisors) => k.val) e))

theorem summable_cols {α : Type} [Fintype α] (f : ℕ × α → ℂ) (c : α → ℝ)
    (h : ∀ j k, ‖f (j,k)‖ ≤ c k * (1/4:ℝ)^j) : Summable fun i => ‖f i‖ := by
  apply (Equiv.prodComm α ℕ).summable_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨?_,(hasSum_fintype _).summable⟩
  intro k
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h j k)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (c k))

end Spec

end Estimate
end MX19
