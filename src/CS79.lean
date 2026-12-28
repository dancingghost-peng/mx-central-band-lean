import Erase79
import Cut79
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

def inner (X t q : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 t, f m * ∑ p ∈ P, residue X q (m*p)
def money (X t : ℕ) (P Q : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ Q, |inner X t q P f|
def signQ (X t : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  if 0 ≤ inner X t q P f then (1:ℝ) else -1
theorem sign_unit (X t : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (q : ℕ) :
    |signQ X t P f q| ≤ 1 := by rw [signQ];split <;> norm_num

theorem linear (X t : ℕ) (P Q : Finset ℕ) (f : ℕ → ℝ) :
    money X t P Q f = ∑ m ∈ Icc 1 t, f m * line X m P Q (signQ X t P f) := by
  let c := signQ X t P f
  have he (q : ℕ) (hq : q ∈ Q) :
      |inner X t q P f| = c q * inner X t q P f := by
    unfold c signQ
    split
    next h => rw [abs_of_nonneg h,one_mul]
    next h => rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  rw [money,sum_congr rfl he]
  simp only [inner,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm,line,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [leg,mul_sum]
  exact sum_congr rfl fun q _ => mul_left_comm _ _ _

theorem square {v : ℕ → ℝ} (hl : M ≤ t)
    (hz : ∀ m ∈ Icc 1 t, f m ≠ 0 → m ≤ M ∧ v m = 1)
    (hv : ∀ m, 0 ≤ v m ∧ v m ≤ 1) (X : ℕ) (P Q : Finset ℕ) :
    money X t P Q f ^2 ≤ normF (pad M) f * full X (pad M) P Q (signQ X t P f) v := by
  let c := signQ X t P f
  let T := (Icc 1 t).filter (fun m => f m ≠ 0)
  have hs : T ⊆ Icc 1 (pad M) := by
    intro m hm
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(hz m h h').1.trans (Nat.le_add_right ..)⟩
  have he : money X t P Q f = ∑ m ∈ T, f m * line X m P Q c := by
    rw [linear]
    symm
    apply sum_subset (filter_subset _ _)
    intro m h h'
    rw [not_not.mp (fun hh => h' (mem_filter.mpr ⟨h,hh⟩)),zero_mul]
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq T f (fun m => line X m P Q c)).trans
  refine mul_le_mul (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (norm_nn _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun m : ℕ => v m * line X m P Q c^2) (fun m _ _ => mul_nonneg (hv m).1 (sq_nonneg _)))
  apply sum_le_sum
  intro m hm
  obtain ⟨h,h'⟩ := mem_filter.mp hm
  rw [(hz m h h').2,one_mul]

end MX79

