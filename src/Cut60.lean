import RawSquare60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Scene
variable (s : Scene)
def atPair (p : Seed) (x : ℤ × ℤ) :=
    ∑ k ∈ s.K.span, ∑ n ∈ s.places, s.couple p x k n

theorem off_part (p : Seed) :
    ∑ x ∈ s.support (bare p), s.atPair p x =
     if p.1.natAbs.Coprime (bare p).P then s.direct p else 0 := by
  by_cases h : p.1.natAbs.Coprime (bare p).P
  · rw [if_pos h,direct]
    refine sum_congr rfl ?_
    intro x _
    rw [atPair,baseK,sum_filter]
    apply sum_congr rfl;intro k _
    by_cases ha : s.keep p k
    · rw [if_pos (show k.Coprime p.2.2.1 ∧ k.Coprime p.2.2.2 ∧ k.Coprime (p.1.natAbs*s.X) from ha),mul_sum]
      apply sum_congr rfl;intro n _
      rw [s.couple_eq]
      split_ifs <;> first | simp;done | exfalso;tauto
    · rw [if_neg (show ¬(k.Coprime p.2.2.1 ∧ k.Coprime p.2.2.2 ∧ k.Coprime (p.1.natAbs*s.X)) from ha)]
      exact sum_eq_zero (fun n _ => (s.couple_eq p x k n).trans (if_neg (fun e => ha e.2.1)))
  · rw [if_neg h]
    exact sum_eq_zero (fun x _ => sum_eq_zero (fun k _ => sum_eq_zero (fun n _ =>
      (s.couple_eq p x k n).trans (if_neg (fun e => h e.1)))))

def determinantZero :=
  ∑ p ∈ s.seeds, ∑ x ∈ (MX49.plane s.U).filter (fun x => (bare p).diff x = 0),
    s.atPair p x

theorem split_det :
    ∑ p ∈ s.seeds, ∑ x ∈ MX49.plane s.U, s.atPair p x = s.complete+s.determinantZero := by
  rw [complete,determinantZero,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  rw [←s.off_part,support,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl;intro x _
  by_cases e : (bare p).diff x = 0 <;> simp [e]
end Scene
end MX60
