import Table48
import Removed48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {H W n : ℕ}
def allRows (n : ℕ) := n.divisorsAntidiagonal.sigma
  fun p => p.1.divisorsAntidiagonal ×ˢ p.2.divisorsAntidiagonal
abbrev Mark := Σ _ : Two, Two × Two
def unpack (a : Mark) := glue a.2.2 a.2.1
def mark (x : Four) : Mark := ⟨(times (inn x),times (out x)),inn x,out x⟩
def full (H n : ℕ) := ((allRows n).image unpack).filter fun x =>
  Rough (cut H) x.u ∧ Rough (cut H) x.j ∧ Rough (cut H) x.k ∧ Rough (cut H) x.v
theorem undo_mark {a : Mark} (h : a ∈ allRows n) : mark (unpack a) = a := by
  rcases a with ⟨⟨p,q⟩,⟨k,j⟩,u,v⟩
  obtain ⟨_,hp⟩ := mem_sigma.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have h₁ : k*j = p := (Nat.mem_divisorsAntidiagonal.mp ha).1
  have h₂ : u*v = q := (Nat.mem_divisorsAntidiagonal.mp hb).1
  subst p q
  rfl
theorem mem_full {x : Four} : x ∈ full H n ↔ x.prod = n ∧
    Rough (cut H) x.u ∧ Rough (cut H) x.j ∧ Rough (cut H) x.k ∧ Rough (cut H) x.v := by
  rw [full,mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).1).1
    have hh := congrArg Sigma.fst (undo_mark ha)
    rw [← hh] at he
    exact ⟨he,h⟩
  · rintro ⟨rfl,h⟩
    have h₁ : times (inn x) ≠ 0 := mul_ne_zero (by have := h.2.2.1.1; exact Nat.ne_of_gt (by omega : 0 < x.k))
      (by have := h.2.1.1; exact Nat.ne_of_gt (by omega : 0 < x.j))
    have h₂ : times (out x) ≠ 0 := mul_ne_zero (by have := h.1.1; exact Nat.ne_of_gt (by omega : 0 < x.u))
      (by have := h.2.2.2.1; exact Nat.ne_of_gt (by omega : 0 < x.v))
    exact ⟨mem_image.mpr ⟨mark x,mem_sigma.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,mul_ne_zero h₁ h₂⟩,
       mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,h₁⟩,
       Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,h₂⟩⟩⟩,rfl⟩,h⟩
theorem convolution_four (H n : ℕ) : (F (cut H)^4) n = ((full H n).card:ℝ) := by
  let f := F (cut H)
  have hin : Set.InjOn unpack (allRows n) := by
    intro a ha b hb he
    exact (undo_mark ha).symm.trans ((congrArg mark he).trans (undo_mark hb))
  change (f^4) n = _
  rw [show (4:ℕ) = 2+2 by decide,pow_add,pow_two,ArithmeticFunction.mul_apply]
  symm
  rw [full,← sum_boole (s:=(allRows n).image unpack) (p:=fun x =>
    Rough (cut H) x.u ∧ Rough (cut H) x.j ∧ Rough (cut H) x.k ∧ Rough (cut H) x.v)]
  rw [sum_image hin,allRows,sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [sum_product, ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  change (if Rough (cut H) b.1 ∧ Rough (cut H) a.2 ∧ Rough (cut H) a.1 ∧ Rough (cut H) b.2 then (1:ℝ) else 0) =
    f a.1 * f a.2 * (f b.1 * f b.2)
  have hit (x : ℕ) : f x = if Rough (cut H) x then 1 else 0 := by
    by_cases hx : Rough (cut H) x
    · rw [if_pos hx]; exact if_pos hx
    · rw [if_neg hx]; exact if_neg hx
  rw [hit,hit,hit,hit]
  by_cases h₁ : Rough (cut H) a.1 <;> by_cases h₂ : Rough (cut H) a.2 <;>
    by_cases h₃ : Rough (cut H) b.1 <;> by_cases h₄ : Rough (cut H) b.2 <;>
    simp [h₁,h₂,h₃,h₄]
theorem complement (s : Support H) (n : ℕ) :
    -power H 4 n - R4 s n = -(((full H n \ s.rows).card:ℕ):ℝ)/4 := by
  let r := s.rows.filter fun x => x.prod = n
  have hr : r ⊆ full H n := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨a,b,c,d,_⟩ := s.valid x hx
    exact mem_full.mpr ⟨he,a,b,c,d⟩
  have hd : full H n \ s.rows = full H n \ r := by
    ext x
    simp only [mem_sdiff,r,mem_filter]
    by_cases hx : x ∈ full H n
    · simp [hx,(mem_full.mp hx).1]
    · simp [hx]
  have hR : R4 s n = (r.card:ℝ)*(-(1:ℝ)/4) := by
    rw [R4,← sum_filter,sum_const,nsmul_eq_mul]
  rw [hd,card_sdiff_of_subset hr,Nat.cast_sub (card_le_card hr),hR,power,convolution_four]
  push_cast
  ring
end MX48
