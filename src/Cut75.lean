import Slice75
import Bilinear75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

structure Axis (H Y M : ℕ) (A : Finset Two) : Prop extends Side H Y M where
  rough : MX74.admissible H A
  extent : A.image times ⊆ Icc 1 M

theorem sliced (ls : LS) (h : MX53.Room H) (hm : Axis H Y M A) (hn : Axis H Y N C)
    (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y) (t : ℕ) :
    fare H Q (slice A C t) ≤ 5*logScale H^2 * (rate H * M*N) := by
  have he : slice A C t = fun q χ => ∑ i ∈ range (period M),
      MX74.weight M i * part A C M N t i q χ := by
    funext s χ
    exact split_slice hm.extent hn.extent t χ
  rw [he]
  apply (expand H Q (range (period M)) (MX74.weight M) (part A C M N t)).trans
  have hr := rate_nn H
  apply le_trans _ (mul_le_mul_of_nonneg_right (step_factor h hm.toSide)
    (by positivity : 0 ≤ rate H * (M:ℝ)*N))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply bill ls h hm.toSide hn.toSide _ _ hu hs
  · exact w_le h hm.rough (fun m => by simp only [lowerWave,E,Circle.norm_coe])
  exact w_le h hn.rough (fun n => by simp only [upperWave,E,Circle.norm_coe])

end MX75
