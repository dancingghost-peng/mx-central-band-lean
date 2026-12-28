import Expand19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {C : Finset Four} {Q : Finset ℕ}

abbrev Rec := Σ _q : ℕ, Σ _y : ℕ, Two × Two
def Rec.n (x : Rec) := times x.2.2.1
def Rec.k (x : Rec) := x.2.2.2.1
def Rec.j (x : Rec) := x.2.2.2.2
def Rec.r (x : Rec) := ((x.n:ℤ) - (x.k:ℤ)*x.j)/x.1
def Rec.key (x : Rec) := (x.r,x.n,x.k)
def records (h : Cover C Q) (R : ℕ) : Finset Rec :=
  (h.qs.sigma (fun q => (units q).sigma
    (fun y => hits C q y ×ˢ hits C q y))).filter
    (fun x => ¬near x.1 R x.2.2.1 x.2.2.2)
def weight (h : Cover C Q) (p : Test) (X : ℕ) (x : Rec) :=
  (h.ψ₀ x.1:ℂ) * high X x.1 x.2.1 p

theorem far_eq (h : Cover C Q) (p : Test) (X R : ℕ) :
    paired h p X (fun q i j => ¬near q R i j) = ∑ x ∈ records h R, weight h p X x := by
  simp only [records,sum_filter,sum_sigma,sum_product,weight,paired,mul_sum,mul_ite,mul_zero]

theorem constraints {h : Cover C Q} {R : ℕ} {x : Rec} (hx : x ∈ records h R) :
    (x.n:ℤ) = x.k*x.j + x.r*x.1 ∧ x.r ≠ 0 ∧
    x.n ∈ (C.image inn).image times ∧ x.k ∈ (C.image inn).image Prod.fst := by
  obtain ⟨ha,he⟩ := mem_filter.mp hx
  obtain ⟨_,hy⟩ := mem_sigma.mp ha
  obtain ⟨_,hz⟩ := mem_sigma.mp hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  obtain ⟨h₅,h₆⟩ := mem_filter.mp h₂
  have hd := Nat.modEq_iff_dvd.mp (h₆.trans h₄.symm :
    times x.2.2.2 ≡ times x.2.2.1 [MOD x.1])
  have hd' : (x.1:ℤ) ∣ (x.n:ℤ) - x.k*x.j := by
    simpa only [Rec.n,Rec.k,Rec.j,times,Nat.cast_mul] using hd
  have hr : (x.n:ℤ) = x.k*x.j+x.r*x.1 := by
    rw [Rec.r,Int.ediv_mul_cancel hd']; ring
  refine ⟨hr,?_,mem_image_of_mem _ h₃,mem_image_of_mem _ h₅⟩
  intro h0
  rw [h0,zero_mul,add_zero] at hr
  have hh : times x.2.2.1 = times x.2.2.2 := by
    change x.n = x.k*x.j
    exact_mod_cast hr
  exact he (by unfold near; rw [hh]; omega)

theorem shared {h : Cover C Q} {R : ℕ} {x y : Rec} (hx : x ∈ records h R)
    (hy : y ∈ records h R) (he : x.key = y.key) (hc : IsCoprime x.r (x.k:ℤ)) :
    x.r ∣ ((x.j:ℤ)-y.j) := by
  simp only [Rec.key,Prod.mk.injEq] at he
  have ht := (constraints hy).1
  rw [← he.1, ← he.2.1, ← he.2.2] at ht
  exact common_r hc (constraints hx).1 ht

theorem key_count (h : Cover C Q) (R : ℕ) :
    ((records h R).image Rec.key).card ≤
      ((records h R).image Rec.r).card * ((C.image inn).card * ((C.image inn).image Prod.fst).card) := by
  have hs : (records h R).image Rec.key ⊆
      ((records h R).image Rec.r) ×ˢ ((C.image inn).image times) ×ˢ ((C.image inn).image Prod.fst) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr (constraints hx).2.2⟩
  apply (card_le_card hs).trans
  rw [card_product,card_product]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card_image_le)
end MX19
