import Range69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open Real
variable {H d l u : ℕ}
def limit (H : ℕ) := (Real.log H)^4000
def initial (u : ℕ) := (range (u+1)).filter Nat.Prime
def count (u : ℕ) (r : ZMod d) := ((initial u).filter (fun p : ℕ => (p:ZMod d) = r)).card

/-- Ordinary prime counts only, no weighted convolutions or character sum estimates. -/
def AP (H : ℕ) := ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ limit H →
  ∀ u : ℕ, MX48.cut H / 2 ≤ (u:ℝ) → u ≤ 2*H →
    ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
      |(count u r:ℝ) - b| ≤ (u:ℝ)/(2*limit H^2)

theorem prime_prefix (a : AP H) (hp : 0 < limit H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H) {χ : Ch d} (hc : χ ∈ prim d)
    (hl : MX48.cut H / 2 ≤ (u:ℝ)) (ht : u ≤ 2*H) :
    ‖∑ p ∈ initial u, χ p‖ ≤ (u:ℝ)/(2*limit H) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b,hb⟩ := a d hd hu u hl ht
  have hne : χ ≠ 1 := by
    intro he
    have hg : χ.conductor = d := (mem_filter.mp hc).2
    have := χ.eq_one_iff_conductor_eq_one.mp he
    omega
  have eq : ∑ p ∈ initial u, χ p = ∑ r : ZMod d, (((count u r:ℝ)-b:ℝ):ℂ) * χ r := by
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast,sub_mul,sum_sub_distrib,←mul_sum,
      MulChar.sum_eq_zero_of_ne_one hne,mul_zero,sub_zero]
    rw [←sum_fiberwise_of_maps_to (s:=initial u) (t:=univ) (g:=fun p : ℕ => (p:ZMod d))
      (fun _ _ => mem_univ _) (fun p => χ (p:ZMod d))]
    apply sum_congr rfl
    intro r _
    rw [count,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun p h => congrArg χ (mem_filter.mp h).2
  rw [eq]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (u:ℝ)/(2*limit H^2)) ?_).trans
  · rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    calc
      _ ≤ limit H * ((u:ℝ)/(2*limit H^2)) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp
  intro r _
  by_cases h : IsUnit r
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one r)).trans (hb r h)
  rw [χ.map_nonunit h,mul_zero,norm_zero]
  positivity

theorem interval (a : AP H) (hp : 0 < limit H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H) {χ : Ch d} (hc : χ ∈ prim d)
    (hl : MX48.cut H < (l:ℝ)) (hl₂ : 2 ≤ l) (hlu : l ≤ u) (ht : u ≤ 2*H) :
    ‖∑ p ∈ (Icc l u).filter Nat.Prime, χ p‖ ≤ (u:ℝ)/(limit H) := by
  have hL : MX48.cut H/2 ≤ ((l-1:ℕ):ℝ) := by
    have hh : (2:ℝ) ≤ l := by exact_mod_cast hl₂
    rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
    linarith
  have hU : ((l-1:ℕ):ℝ) ≤ u := by exact_mod_cast (show l-1 ≤ u by omega)
  let J := (Icc l u).filter Nat.Prime
  have h : initial u = J ∪ initial (l-1) := by
    ext x
    simp only [initial,J,mem_filter,mem_range,mem_union,mem_Icc]
    by_cases hx : x.Prime <;> simp [hx] <;> omega
  have hj : Disjoint J (initial (l-1)) := by
    rw [disjoint_left]
    intro x hx ha
    have := (mem_Icc.mp (mem_filter.mp hx).1).1
    have := mem_range.mp (mem_filter.mp ha).1
    omega
  have ht₁ := prime_prefix a hp hd hu hc (hL.trans hU) ht
  have ht₂ := prime_prefix a hp hd hu hc hL (by omega)
  rw [h,sum_union hj] at ht₁
  change ‖∑ p ∈ J, χ p‖ ≤ _
  have he := norm_sub_le ((∑ p ∈ J, χ p) + ∑ p ∈ initial (l-1), χ p)
    (∑ p ∈ initial (l-1), χ p)
  rw [add_sub_cancel_right] at he
  apply (he.trans (add_le_add ht₁ ht₂)).trans
  field_simp
  linarith
end MX69
