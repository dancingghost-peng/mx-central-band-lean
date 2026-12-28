import Form73
import Zero73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open scoped ComplexConjugate
variable {α β : ℕ → ℂ} {i j : ℕ}
theorem dev_real (X d p n m : ℕ) :
    conj (dev X d p n m) = dev X d p n m := by
  simp [dev,ind,apply_ite (starRingEnd ℂ)]

theorem line_sum (A : Finset ℕ) (α : ℕ → ℂ) (X m w : ℕ) :
    line A α X m w = ∑ n ∈ A, α n * ind w (m*n) X := by
  simp [line,inputs,sum_filter,ind,mul_ite]

theorem row (A : Finset ℕ) (α : ℕ → ℂ) (X d p m : ℕ) :
    F A α X d p m = ∑ n ∈ A, α n * dev X d p n m := by
  simp only [F,line_sum,dev,sum_div,mul_sub,←mul_div_assoc,sum_sub_distrib]

def meet (A : Finset ℕ) (d : ℕ) := (A ×ˢ A).filter (fun u => compatible d u.1 u.2)

theorem kernel (A : Finset ℕ) (α : ℕ → ℂ) (M X d p r : ℕ) :
    form M (F A α X d p) (F A α X d r) =
      ∑ u ∈ A ×ˢ A, α u.1 * conj (α u.2) * two M X d p r u.1 u.2 := by
  have h (m : ℕ) :
      F A α X d p m * conj (F A α X d r m) =
      ∑ u ∈ A ×ˢ A, α u.1 * conj (α u.2) *
        (dev X d p u.1 m * dev X d r u.2 m) := by
    simp only [row,map_sum,map_mul,dev_real,sum_mul_sum,sum_product]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  simp only [form,h]
  rw [sum_tri M (A ×ˢ A) (fun u m => α u.1*conj (α u.2) *
    (dev X d p u.1 m * dev X d r u.2 m))]
  exact sum_congr rfl fun u _ => mul_tri M _ _

theorem common_wave (hd : 0 < d) (hx : X.Coprime d) (hp : 0 < p) (hr : 0 < r)
    (ha : (d*p).Coprime r) (h1 : ∀ n ∈ A, n.Coprime p) (h2 : ∀ n ∈ A, n.Coprime r)
    (M : ℕ) (α : ℕ → ℂ) :
    form M (F A α X d p) (F A α X d r) =
      ∑ u ∈ meet A d, α u.1 * conj (α u.2) * delta M d p r (rep X d p r u.1 u.2) := by
  rw [kernel,meet,sum_filter]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hi,hj⟩ := mem_product.mp hu
  rw [exact_pair M hd hp hr hx ha (h1 _ hi) (h2 _ hj)]
  unfold wave
  split <;> simp

theorem short_cp (b : Block H M N A) (hp : p.Prime) (hs : (p:ℝ) ≤ cut H) (hi : i ∈ A) :
    i.Coprime p := by
  obtain ⟨hh,hr⟩ := mem_filter.mp (b.rough hi)
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hh'
  exact (hr p (Nat.mem_primeFactors.mpr
    ⟨hp,hh',(show 0 < i from (mem_Icc.mp hh).1).ne'⟩)).not_ge hs

theorem support (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N) :
    ((meet A d).card:ℝ) ≤ 6*N^2/(d:ℝ) := by
  have h : ((A.card):ℝ) ≤ 2*N := by
    apply (Nat.cast_le.mpr (card_le_card b.size)).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    push_cast;exact le_rfl
  have he : ((meet A d).card:ℝ) =
      ∑ i ∈ A, ((A.filter fun j => compatible d i j).card:ℝ) := by
    rw [←mul_one ((meet A d).card:ℝ),←nsmul_eq_mul,←sum_const,meet,sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  apply le_trans (b:=∑ _i ∈ A, (2*N/(d:ℝ)+1))
  · apply sum_le_sum
    intro i _
    have hh := class_size (N:=2*N) (s:=A.filter fun j => compatible d i j) hd
      (fun j hj => (mem_Icc.mp (b.size (mem_filter.mp hj).1)).2)
      (fun j hj k hk => (mem_filter.mp hj).2.2.2.symm.trans (mem_filter.mp hk).2.2.2)
    push_cast at hh;exact hh
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*N/(d:ℝ)+1)).trans
  have hg : 1 ≤ (N:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  apply le_trans (b:=2*N*(3*((N:ℝ)/d)))
  · rw [mul_div_assoc];gcongr;linarith
  exact le_of_eq (by ring)
end Shift
end MX73
