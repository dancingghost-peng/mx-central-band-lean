import Exit76
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX54 (cpp unit_card)
variable {a b : ℕ}
theorem reduce_arg (X q n : ℕ) : residue X q (n%q) = residue X q n := by
  simp only [residue,Nat.mod_mod,cpp]
theorem nonunit (hc : X.Coprime q) (ha : ¬a.Coprime q) (m : ℕ) :
    residue X q (a*m) = 0 := by
  have hp : ¬ (a*m).Coprime q := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
  have hx : ¬ a*m%q = X%q := fun h => hp ((show Nat.ModEq q (a*m) X from h).gcd_eq.trans hc)
  rw [residue,if_neg hx,if_neg hp,sub_zero]

theorem residues (hq : 0<q) (X : ℕ) (Q : Finset ℕ) (hs : Q ⊆ range q) :
    (∑ n ∈ Q, residue X q n) = (if X%q ∈ Q then 1 else 0) -
      ((Q.filter (fun n => n.Coprime q)).card:ℝ) * (1/q.totient) := by
  unfold residue
  rw [sum_sub_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one]
  have h : Q.filter (fun n => n%q = X%q) = Q.filter (fun n => n = X%q) := by
    apply filter_congr
    intro n hn
    rw [Nat.mod_eq_of_lt (mem_range.mp (hs hn))]
  rw [h]
  by_cases he : X%q ∈ Q <;> simp [he,filter_eq']

theorem subcycle (hq : 0<q) (X : ℕ) (Q : Finset ℕ) (hs : Q ⊆ range q) :
    |∑ n ∈ Q, residue X q n| ≤ 1 := by
  have hp := Nat.totient_pos.mpr hq
  have hu : (Q.filter (fun n => n.Coprime q)).card ≤ q.totient :=
    (card_le_card (filter_subset_filter (fun n : ℕ => n.Coprime q) hs)).trans_eq (unit_card q)
  have hi := (div_le_one (by exact_mod_cast hp : (0:ℝ)<q.totient)).mpr
    (Nat.cast_le.mpr hu)
  rw [residues hq X Q hs,←div_eq_mul_one_div,abs_le]
  have hn : 0 ≤ ((Q.filter (fun n => n.Coprime q)).card:ℝ)/q.totient := by positivity
  split <;> constructor <;> linarith

theorem cycle (hq : 0<q) (X : ℕ) : ∑ n ∈ range q, residue X q n = 0 := by
  have hp := Nat.totient_pos.mpr hq
  have hh : ((range q).filter (fun n => n.Coprime q)).card = q.totient := unit_card q
  rw [residues hq X _ Subset.rfl,if_pos (mem_range.mpr (Nat.mod_lt _ hq)),hh,
    ←div_eq_mul_one_div,div_self (by positivity),sub_self]

theorem inject (ha : a.Coprime q) (hm : m ≤ q) :
    Set.InjOn (fun i => a*i%q) ↑(range m) := by
  intro i hi j hj hij
  have hh := Nat.ModEq.cancel_left_of_coprime ha.symm (show Nat.ModEq q (a*i) (a*j) from hij)
  exact hh.eq_of_lt_of_lt ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm)
theorem reduce_sum (ha : a.Coprime q) (hm : m ≤ q) (X : ℕ) :
    (∑ n ∈ range m, residue X q (a*n)) =
    ∑ n ∈ (range m).image (fun i => a*i%q), residue X q n := by
  rw [sum_image (inject ha hm)]
  simp only [reduce_arg]
theorem onto (hq : 0<q) (a m : ℕ) :
    (range m).image (fun i => a*i%q) ⊆ range q := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact mem_range.mpr (Nat.mod_lt _ hq)
theorem fullcycle (hq : 0<q) (ha : a.Coprime q) (X : ℕ) :
    ∑ n ∈ range q, residue X q (a*n) = 0 := by
  have he := eq_of_subset_of_card_le (onto hq a q) (by rw [card_image_of_injOn (inject ha le_rfl)])
  rw [reduce_sum ha le_rfl,he,cycle hq]

theorem prefix_err (hq : 0 < q) (hx : X.Coprime q) (a m : ℕ) :
    |∑ n ∈ range m, residue X q (a*n)| ≤ 1 := by
  by_cases ha : a.Coprime q
  · induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ q
      · rw [reduce_sum ha hm]
        exact subcycle hq X _ (onto hq a m)
      have hi := ih (m-q) (by omega)
      have he (n : ℕ) : residue X q (a*(q+n)) = residue X q (a*n) := by
        rw [←reduce_arg X q (a*(q+n)),Nat.mul_add, Nat.add_mod, Nat.mul_mod_left,
          zero_add,Nat.mod_mod,reduce_arg]
      conv_lhs => enter [1];rw [show m = q+(m-q) by omega,sum_range_add]
      simp only [he,fullcycle hq ha,zero_add]
      exact hi
  simp [nonunit hx ha]

theorem stretch (hq : 0 < q) (hx : X.Coprime q) (a l u : ℕ) :
    |∑ n ∈ Ico l u, residue X q (a*n)| ≤ 2 := by
  by_cases h : l ≤ u
  · rw [sum_Ico_eq_sub _ h]
    exact (abs_sub ..).trans (by linarith [prefix_err hq hx a l,prefix_err hq hx a u])
  simp [Ico_eq_empty_of_le (le_of_not_ge h)]
end MX77
