import Alias70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

theorem unique_q (cp : 0 < c) (hr : r ≠ 0) {q' : ℕ}
    (h : Meets n k j c q r) (h' : Meets n k j c q' r) : q = q' := by
  unfold Meets at *
  exact Nat.cast_injective (R:=ℤ) (mul_left_cancel₀ (mul_ne_zero hr (by positivity)) (h.symm.trans h'))

theorem unique_r (cp : 0 < c) (qp : 1 < q) {r' : ℤ}
    (h : Meets n k j c q r) (h' : Meets n k j c q r') : r = r' := by
  unfold Meets at *
  exact mul_right_cancel₀ (show (c:ℤ) ≠ 0 by positivity)
    (mul_right_cancel₀ (show (q:ℤ) ≠ 0 by positivity) (h.symm.trans h'))

theorem pivot (a : Context s n k j c) (h : ℤ) :
    (∑ q ∈ mods s, if Gate n k j c q then wave s q n h else 0) =
    factor s * ∑ r ∈ rt s, s.leg r k n j c h := by
  let F (q : ℕ) (r : ℤ) := if Meets n k j c q r then s.leg r k n j c h else 0
  have row (q) (hq : q ∈ mods s) :
      (if Gate n k j c q then wave s q n h else 0) =
      factor s * ∑ r ∈ rt s, F q r := by
    have qp := (extract hq).1
    by_cases hg : Gate n k j c q
    · obtain ⟨r,hr,he,hg'⟩ := from_q a hq hg
      rw [if_pos hg,sum_eq_single_of_mem r hr]
      · unfold F
        rw [if_pos he]
        exact leg_eq qp hg.1 (mem_erase.mp hr).1 a.cp he hg' h
      intro r' _ hn
      exact if_neg (fun hv => hn (unique_r a.cp qp hv he))
    rw [if_neg hg,sum_eq_zero,mul_zero]
    intro r hr
    unfold F
    split_ifs with he
    · by_contra hn
      obtain ⟨q',_,he',hg'⟩ := from_r a hr hn
      exact hg (unique_q a.cp (mem_erase.mp hr).1 he' he ▸ hg')
    rfl
  rw [sum_congr rfl row,←mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  by_cases e : s.leg r k n j c h = 0
  · simp [F,e]
  obtain ⟨q,hq,he,_⟩ := from_r a hr e
  rw [sum_eq_single_of_mem q hq]
  · exact if_pos he
  intro q' _ hn
  exact if_neg (fun hv => hn (unique_q a.cp (mem_erase.mp hr).1 hv he))
end MX70
