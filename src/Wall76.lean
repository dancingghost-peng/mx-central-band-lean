import Log76
import Coarse76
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

def cutters (u d : ℕ) := (Ioc 0 ⌊(u:ℝ)/d⌋₊).filter Nat.Prime

theorem cut_cost (u d : ℕ) : ∑ p ∈ cutters u d, log p ≤ 4 * ((u:ℝ)/d) := by
  apply le_trans (b:=Chebyshev.theta ((u:ℝ)/d))
  · exact le_rfl
  apply (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (by positivity)

theorem clean_div (ha : clean Y Z q) (hd : d ∣ q) : clean Y Z d :=
  fun p hp h1 h2 h => ha p hp h1 h2 (h.trans hd)

def line (q u d : ℕ) := ∑ p ∈ cutters u d, if q=d*p then log p else 0
theorem line_nn (q u d : ℕ) : 0 ≤ line q u d := by
  apply sum_nonneg
  intro p h
  split
  · exact prime_log (mem_filter.mp h).2
  exact le_rfl

theorem mark (hu : q ≤ u) (ha : clean Y Z q) (hp : p ∈ q.primeFactors) :
    q/p ∈ clearSet Y Z u ∧ log p ≤ line q u (q/p) := by
  obtain ⟨h,hd,hq⟩ := Nat.mem_primeFactors.mp hp
  have he := Nat.div_mul_cancel hd
  have hl : 0 < q/p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd) h.pos
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,(Nat.div_le_self ..).trans hu⟩,
    clean_div ha (show q/p ∣ q from ⟨p,he.symm⟩)⟩,?_⟩
  have hm : p ∈ cutters u (q/p) := by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor ?_⟩,h⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast he.le.trans hu
  unfold line
  apply le_trans _ (single_le_sum (f:=fun a => if q=q/p*a then log a else 0) ?_ hm)
  · rw [if_pos he.symm]
  intro i hi
  split
  · exact prime_log (mem_filter.mp hi).2
  exact le_rfl

theorem one_log (hu : q ≤ u) (hp : 0 < q) (ha : clean Y Z q) (hc : cubeless q) :
    log q ≤ 2 * ∑ d ∈ clearSet Y Z u, line q u d := by
  apply (log_short hp hc).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : q.primeFactors.image (fun p => q/p) ⊆ clearSet Y Z u := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact (mark hu ha hp).1
  have hi : Set.InjOn (fun p => q/p) ↑q.primeFactors := by
    intro i h j g hh
    have hd := Nat.dvd_of_mem_primeFactors h
    have hg := Nat.dvd_of_mem_primeFactors g
    have hn : 0 < q/i := Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.prime_of_mem_primeFactors h).pos
    apply Nat.eq_of_mul_eq_mul_left hn
    change q/i = q/j at hh
    rw [Nat.div_mul_cancel hd,hh,Nat.div_mul_cancel hg]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => line_nn ..))
  rw [sum_image hi]
  exact sum_le_sum fun _ h => (mark hu ha h).2

theorem all_log (hz : 0 < Z) (hu : u ≤ (Z+1)^r) (hq : Q ⊆ Icc 1 u)
    (ha : ∀ q ∈ Q, clean Y Z q) (hc : ∀ q ∈ Q, cubeless q) :
    ∑ q ∈ Q, log q ≤ 8*(u:ℝ) * (mass Y * (2*(2:ℝ)^r)) := by
  apply (sum_le_sum fun q h => one_log (mem_Icc.mp (hq h)).2
    (mem_Icc.mp (hq h)).1 (ha q h) (hc q h)).trans
  rw [←mul_sum,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (clear_recip Y hz hu)
    (by positivity : 0 ≤ 8*(u:ℝ)))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro d _
  have hh : (∑ q ∈ Q, line q u d) ≤ ∑ p ∈ cutters u d, log p := by
    unfold line
    rw [sum_comm]
    apply sum_le_sum
    intro p h
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact prime_log (mem_filter.mp h).2
  exact (mul_le_mul_of_nonneg_left (hh.trans (cut_cost u d))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end MX76
