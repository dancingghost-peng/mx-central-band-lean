import Pool76
import Squares76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

def damage (Y X : ℕ) :=
  MX53.B^3 * √(loss Y X * (X*(exp 4*(1+log X))^3))

theorem bad_pool (a : MX53.Room H) (ht : t ≤ H/2) (hx : t < X)
    (hy : 0 < Y) (hu : 1 < X) (B : ℝ) :
    (∑ x ∈ pool H X t B, if bad Y (X-x.prod) then MX53.tau (X-x.prod) else 0) ≤
      damage Y X := by
  apply (pool_cost a ht hx (Subset.refl (pool H X t B))
    (fun i => if bad Y i then MX53.tau i else 0) (fun i => by
      split
      · exact MX53.tn i
      exact le_rfl)).trans
  rw [←sum_filter]
  have := MX53.bp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (weighted_square hy hu)))

theorem reads_tau (hm : 0 < m) (Q : Finset ℕ) :
    ((reads Q m).card:ℝ) ≤ MX53.tau m := by
  exact Nat.cast_le.mpr (card_le_card fun q h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩)

end MX76
