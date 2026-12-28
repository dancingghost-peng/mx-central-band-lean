import Core79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def prod (x : ℕ × ℕ) := x.1*x.2
theorem fiber (S : Finset (ℕ × ℕ)) (hn : 0<n) :
    (↑(S.filter (fun x => prod x = n)).card:ℝ) ≤ tau n := by
  let T := S.filter fun x => prod x = n
  have hi : Set.InjOn (fun x : ℕ × ℕ => x.2) ↑T := by
    rintro ⟨u,p⟩ hu ⟨v,r⟩ hv he
    change p = r at he
    subst r
    have ha : u*p = n := (mem_filter.mp hu).2
    have hb : v*p = n := (mem_filter.mp hv).2
    have hp := Nat.pos_of_ne_zero (right_ne_zero_of_mul (ha.trans_ne hn.ne'))
    rw [Nat.eq_of_mul_eq_mul_right hp (ha.trans hb.symm)]
  have hs : T.image Prod.snd ⊆ n.divisors := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    have h : x.1*x.2 = n := (mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.1,h.symm.trans (Nat.mul_comm ..)⟩,hn.ne'⟩
  have he := card_le_card hs
  rw [card_image_of_injOn hi] at he
  exact Nat.cast_le.mpr he

theorem project (w : Window H X M N P Q) :
    (∑ m ∈ Icc 1 M, ∑ p ∈ P, tau (X-m*p)^3) ≤
      ∑ n ∈ Ico 1 X, tau n * tau (X-n)^3 := by
  let S := (Icc 1 M) ×ˢ P
  have ha (x : ℕ × ℕ) (hx : x ∈ S) : prod x ∈ Ico 1 X :=
    w.point (mem_product.mp hx).1 (mem_product.mp hx).2
  change (∑ m ∈ Icc 1 M, ∑ p ∈ P, tau (X-prod (m,p))^3) ≤ _
  rw [←sum_product',←sum_fiberwise_of_maps_to (s:=S) (t:=Ico 1 X) (g:=prod) ha]
  apply sum_le_sum
  intro n hn
  have he (x : ℕ × ℕ) (hx : x ∈ S.filter fun x => prod x = n) :
      tau (X-prod x)^3 = tau (X-n)^3 := by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (fiber S (mem_Ico.mp hn).1) (pow_nonneg (tn _) _)

end MX79

