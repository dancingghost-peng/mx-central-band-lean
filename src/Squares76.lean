import Log76
import Moment76
import Holder76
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

def bad (Y m : ℕ) := ∃ p : ℕ, Y < p ∧ p^2 ∣ m
def excluded (Y N : ℕ) := (Icc 1 N).filter (bad Y)
def loss (Y N : ℕ) := (1+log N)*((N:ℝ)/Y)
theorem square_count (hy : 0 < Y) (N : ℕ) :
    ((excluded Y N).card:ℝ) ≤ loss Y N := by
  have hs : excluded Y N ⊆ (Ioc Y N).biUnion (fun p => MX55.multiples55 N (p*p)) := by
    intro m hm
    obtain ⟨hh,p,hp,hd⟩ := mem_filter.mp hm
    obtain ⟨hm,hu⟩ := mem_Icc.mp hh
    rw [sq] at hd
    have hx := (Nat.le_of_dvd hm ((dvd_mul_right p p).trans hd)).trans hu
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp,hx⟩,MX55.has_multiple hm hu hd⟩
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)/Y))
  rw [sum_mul]
  have hh : Ioc Y N ⊆ Icc 1 N := fun p h =>
    mem_Icc.mpr ⟨hy.trans (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  apply (MX55.number N (p*p)).trans
  have hl : (Y:ℝ) ≤ p := Nat.cast_le.mpr (mem_Ioc.mp hp).1.le
  rw [Nat.cast_mul,←div_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hl) (by positivity)

theorem count_full (hm : m ≤ X) : cnt X m = MX53.tau m := by
  have h : pieces X m = m.divisors := by
    apply filter_true_of_mem
    intro d hd
    exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_mem_divisors hd)
      (Nat.lt_succ_of_le ((Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hm))
  rw [cnt,h,MX53.tau]

theorem weighted_square (hy : 0 < Y) (hx : 1 < X) :
    (∑ m ∈ excluded Y X, MX53.tau m)^2 ≤ loss Y X * (X*(exp 4*(1+log X))^3) := by
  have hl := log_nonneg (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
  have hg := MX75.pos_stock X
  apply (step (excluded Y X) MX53.tau).trans
  apply mul_le_mul (square_count hy X) _ (by positivity) (by unfold loss;positivity)
  apply le_trans _ ((moments X 2 X).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (MX75.upper_mass hx) _) (Nat.cast_nonneg _)))
  apply le_trans (b:=∑ m ∈ excluded Y X, cnt X m ^ 2)
  · exact le_of_eq (sum_congr rfl fun _ h => by rw [count_full (mem_Icc.mp (mem_filter.mp h).1).2])
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

end MX76
