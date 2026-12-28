import Rare78
import Tri78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

abbrev Mark := (z : Row) × ℕ
def pos (a : Mark) := val a.1 * a.2
variable {S : Finset Mark}
def FromRows (A : Finset Four) (S : Finset Mark) :=
  ∀ a ∈ S, a.1.1 ∈ A

theorem fiber (hr : MX53.Room H) (ha : admissible H A) (hs : FromRows A S)
    (hn : 0<n) : ((S.filter (fun x => pos x = n)).card:ℝ) ≤ MX53.B * MX53.tau n^2 := by
  let f : Mark → Four × ℕ := fun a => (a.1.1,a.2)
  let U := S.filter (fun x => pos x = n)
  have hp (x : Mark) (hx : x ∈ U) : x.1.1.prod*x.2*x.1.2=n := by
    rw [mul_right_comm]
    exact (mem_filter.mp hx).2
  have hb : U.image f ⊆ colsAt A n ×ˢ n.divisors := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hs _ (mem_filter.mp hx).1,?_⟩,Nat.mem_divisors.mpr
      ⟨?_,hn.ne'⟩⟩
    · rw [←hp x hx]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [←(mem_filter.mp hx).2]
    exact dvd_mul_left _ _
  have hi : Set.InjOn f ↑U := by
    rintro ⟨⟨b,r⟩,p⟩ hx ⟨⟨c,s⟩,q⟩ hy he
    change (b,p) = (c,q) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hm : b.prod*p*r=n := hp _ hx
    have hh : b.prod*p*s=n := hp _ hy
    have hz : 0<b.prod*p :=
      Nat.pos_of_ne_zero (left_ne_zero_of_mul (hm.trans_ne hn.ne'))
    rw [Nat.eq_of_mul_eq_mul_left hz (hm.trans hh.symm)]
  have hc := card_le_card hb
  rw [card_image_of_injOn hi,card_product] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_mul,sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (MX77.cols_count hr ha hn) (Nat.cast_nonneg _)

def read (X : ℕ) (S : Finset Mark) (q : ℕ) := ∑ x ∈ S, residue X q (pos x)
theorem projected (hr : MX53.Room H) (ha : admissible H A) (hs : FromRows A S)
    (ht : S.image pos ⊆ Ico 1 X) (Q : Finset ℕ) :
    (∑ q ∈ Q, |read X S q|) ≤ MX53.B * taxP X (S.image pos) Q := by
  rw [taxP,mul_sum]
  apply le_trans (b:=∑ q ∈ Q, ∑ n ∈ S.image pos, MX53.B * MX53.tau n^2 * |residue X q n|)
  · apply sum_le_sum
    intro q _
    rw [read,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image pos) (g:=pos)
      (fun x hx => mem_image_of_mem _ hx)]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n hn
    have h := (mem_Ico.mp (ht hn)).1
    have he (x : Mark) (hx : x ∈ S.filter (fun x => pos x = n)) :
        residue X q (pos x) = residue X q n := congrArg _ (mem_filter.mp hx).2
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (fiber hr ha hs h) (abs_nonneg _)
  rw [sum_comm]
  simp only [mul_assoc,mul_sum,le_refl]
end MX78
