import Cells78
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
variable {K : ℝ} {z : Row} {i : ℕ}

def items (H X t : ℕ) (e : Ax) (K : ℝ) (i m : ℕ) :=
  (full H X t e K i).filter fun z => val z=m
def alpha (H X t : ℕ) (e : Ax) (K : ℝ) (i m : ℕ) :=
  ((items H X t e K i m).card:ℝ)
def box (H X t q : ℕ) (e : Ax) (K : ℝ) (i : ℕ) :=
  ∑ m ∈ Icc 1 t, alpha H X t e K i m * ∑ p ∈ bucket H X K i, residue X q (m * p)

theorem nonempty_bucket (hi : i ∈ keys H X K) : (bucket H X K i).Nonempty := by
  obtain ⟨p,hp,he⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩

theorem size_row (hi : i ∈ keys H X K) (hz : z ∈ full H X t e K i) :
    val z ∈ Icc 1 t := by
  obtain ⟨p,hp⟩ := nonempty_bucket hi
  have hm := box_product hz hp
  exact mem_Icc.mpr ⟨val_pos (mem_filter.mp hz).1,(Nat.le_of_dvd
    ((Nat.zero_le _).trans_lt hm.1) (dvd_mul_right _ _)).trans hm.2⟩

theorem rect (H X t q : ℕ) (e : Ax) (K : ℝ) :
    flat H X t q e K = ∑ i ∈ keys H X K, box H X t q e K i := by
  apply sum_congr rfl
  intro j hj
  rw [←sum_fiberwise_of_maps_to (s:=full H X t e K j) (t:=Icc 1 t) (g:=val)
    (fun _ h => size_row hj h)]
  apply sum_congr rfl
  intro m hm
  rw [alpha,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

theorem pinned (hz : z ∈ items H X t e K i m) (hp : p ∈ bucket H X K i) :
    Labels.lower H < m*p ∧ m*p ≤ t := by
  obtain ⟨hh,rfl⟩ := mem_filter.mp hz
  exact box_product hh hp

theorem coeff_bound (hr : MX53.Room H) (ht : t ≤ H/2) (hm : 0<m)
    (X : ℕ) (e : Ax) (K : ℝ) (i : ℕ) :
    alpha H X t e K i m ≤ MX53.B * MX53.tau m := by
  apply le_trans _ (MX77.cols_count hr (MX77.cols ht X e).2 hm)
  apply Nat.cast_le.mpr
  let F := items H X t e K i m
  have he (a : Row) (ha : a ∈ F) : a.1.prod*a.2=m := (mem_filter.mp ha).2
  have hs : F.image Prod.fst ⊆ colsAt (J H X t e) m := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).1,
      ⟨a.2,(he a ha).symm⟩⟩
  have hi : Set.InjOn (fun x : Row => x.1) ↑F := by
    rintro ⟨b,r⟩ ha ⟨d,s⟩ hb h
    change b=d at h
    subst d
    have hp := bpos (mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    have hh : b.prod*r = b.prod*s := (he _ ha).trans (he _ hb).symm
    rw [Nat.eq_of_mul_eq_mul_left hp hh]
  exact (card_image_of_injOn hi).symm.le.trans (card_le_card hs)
end MX78
