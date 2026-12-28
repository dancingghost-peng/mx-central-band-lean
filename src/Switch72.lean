import Lift72
import Mass72
import Signed72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

variable {P V Q : Finset ℕ} {v : ℕ}

def price (P : Finset ℕ) (k v : ℕ) :=
  ∑ j ∈ range (2*k+1), ∑ S ∈ P.powersetCard j, (-1:ℝ)^j / den v S

def err (H X t : ℕ) (e : MX48.Ax) (P : Finset ℕ) (k v : ℕ) :=
  ∑ j ∈ range (2*k+1), ∑ S ∈ P.powersetCard j, |D H X t (pack v S) e|

def hit (H X t : ℕ) (e : MX48.Ax) (P : Finset ℕ) (v : ℕ) :=
  ∑ x ∈ keep H X t e, if sift P v (X-x.prod) then (1:ℝ) else 0

theorem sieve (ht : t < X) (hp : okP H X P) (hv : 0 < v) (k : ℕ) (e : MX48.Ax) :
    hit H X t e P v ≤
      (pop H X t v e:ℝ)*price P k v + err H X t e P k v := by
  have f := sum_le_sum (s:=keep H X t e)
    (fun x _ => sieve_row (X-x.prod) hv (fun p h => (hp p h).1) k)
  apply f.trans
  rw [sum_comm,price,mul_sum,err,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [sum_comm,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro S hs
  rw [←mul_sum,center_price ht hp v e (mem_powersetCard.mp hs).1]
  have h : (-1:ℝ)^j * D H X t (pack v S) e ≤ |D H X t (pack v S) e| := by
    apply (le_abs_self _).trans
    simp [abs_mul]
  rw [mul_add,←mul_div_assoc,←mul_div_assoc,mul_comm ((-1:ℝ)^j) (↑(pop H X t v e):ℝ),add_comm]
  exact add_le_add_right h _

def switched (P Q V : Finset ℕ) (m : ℕ) :=
  Q.filter (fun q => q ∣ m ∧ m/q ∈ V ∧ pass P q)

theorem injection (hm : 0 < n) :
    ((switched P Q V n).card:ℝ) ≤ ∑ v ∈ V, if sift P v n then (1:ℝ) else 0 := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun q => n/q)
  · intro q hq
    obtain ⟨_,hd,hv,hp⟩ := mem_filter.mp hq
    have hpos := Nat.pos_of_dvd_of_pos hd hm
    have hdiv := Nat.div_pos (Nat.le_of_dvd hm hd) hpos
    have hh := Nat.div_mul_cancel hd
    exact mem_filter.mpr ⟨hv,⟨q,hh.symm⟩,by
      have hf : n/(n/q) = q := by nth_rw 1 [←hh];rw [Nat.mul_div_cancel_left _ hdiv]
      rwa [hf]⟩
  intro i hi j hj he
  have hi' := (mem_filter.mp hi).2.1
  have hj' := (mem_filter.mp hj).2.1
  have hp := Nat.div_pos (Nat.le_of_dvd hm hi') (Nat.pos_of_dvd_of_pos hi' hm)
  apply Nat.eq_of_mul_eq_mul_left hp
  change n/i=n/j at he
  rw [Nat.div_mul_cancel hi',he,Nat.div_mul_cancel hj']

def count (H X t : ℕ) (e : MX48.Ax) (P Q V : Finset ℕ) :=
  ∑ x ∈ keep H X t e, ((switched P Q V (X-x.prod)).card:ℝ)

theorem switched_count (ht : t < X) (hp : okP H X P) (hv : ∀ v ∈ V, 0 < v)
    (Q : Finset ℕ) (k : ℕ) (e : MX48.Ax) :
    count H X t e P Q V ≤ ∑ v ∈ V,
      ((pop H X t v e:ℝ)*price P k v + err H X t e P k v) := by
  apply le_trans (b:=∑ v ∈ V, hit H X t e P v)
  · unfold hit
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    have := (mem_filter.mp (mem_filter.mp hx).1).2.2
    exact injection (by omega)
  exact sum_le_sum fun v h => sieve ht hp (hv v h) k e

def C0 (H : ℕ) (B : ℝ) :=
  MX65.bill H (|B|+430)*(2*Y^2*H/(logScale H)^2)*MX53.B^3

theorem real_table (a : MX53.Room H) (ht : t ≤ H/2) (hx : H ≤ X)
    (hp : okP H X P) (hv : ∀ v ∈ V, 0 < v) (Q : Finset ℕ) (k : ℕ) (B : ℝ) :
    (∑ e ∈ centralTags H B, count H X t e P Q V) ≤
      C0 H B * (∑ v ∈ V, max (price P k v) 0) +
      ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v := by
  have h := a.big
  apply (sum_le_sum (s:=centralTags H B) fun e _ =>
    switched_count (by omega : t < X) hp hv Q k e).trans
  simp only [sum_add_distrib]
  apply add_le_add_left
  apply le_trans _ (mul_le_mul_of_nonneg_right (central_mass a ht B)
    (sum_nonneg (fun v _ => le_max_right (price P k v) 0)))
  rw [sum_mul]
  apply sum_le_sum
  intro e _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have hcard : pop H X t v e ≤ (active55 H t e).card :=
    (card_filter_le ..).trans (card_filter_le ..)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) (Nat.cast_nonneg (pop H X t v e))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_max_right ..))
end MX72
