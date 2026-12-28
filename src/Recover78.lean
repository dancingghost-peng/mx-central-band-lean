import Change78
import Price78
import Sieve78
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

variable {l u : Four → ℕ}
def missing (Y X v : ℕ) : ℝ := if rough Y v ∧ ¬v.Coprime X then 1 else 0
def unit (Y X v : ℕ) : ℝ := if rough Y v ∧ v.Coprime X then 1 else 0
theorem m_sub (Y X v : ℕ) : delta Y v = unit Y X v + missing Y X v := by
  by_cases h : rough Y v <;> by_cases h' : v.Coprime X <;> simp [unit,missing,delta,h,h']

theorem absent (hn : n ∈ Ico 1 X) (he : n ∉ spoiled Y X) (hv : v ∣ n) :
    missing Y X v = 0 := by
  rw [missing,if_neg]
  rintro ⟨hr,hg⟩
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  have hi := hr p (Nat.mem_primeFactors.mpr ⟨hp,ha,(Nat.pos_of_dvd_of_pos hv h1).ne'⟩)
  exact he (mem_filter.mpr ⟨hn,p,Nat.mem_primeFactors.mpr ⟨hp,hb,by omega⟩,
    Nat.cast_lt.mp hi,dvd_trans ha hv⟩)

theorem collapse (hr : MX53.Room H) (ha : admissible H A) (hn : n ∈ Ico 1 X)
    (l u : Four → ℕ) (Y : ℕ) :
    |along A l u n (missing Y X)| ≤
      if n ∈ spoiled Y X then MX53.B * MX53.tau n^2 else 0 := by
  by_cases hh : n ∈ spoiled Y X
  · rw [if_pos hh]
    have he : (1:ℝ) ≤ MX53.tau n := by
      unfold MX53.tau
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by have := mem_Ico.mp hn;omega⟩⟩)
    have hm := (MX77.cols_count hr ha (mem_Ico.mp hn).1).trans
      (mul_le_mul_of_nonneg_left (show MX53.tau n ≤ MX53.tau n ^ 2 by nlinarith)
        (by unfold MX53.B;positivity))
    apply le_trans _ hm
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _ ∈ colsAt A n, (1:ℝ))
    · apply sum_le_sum
      intro b _
      unfold onGrid missing
      split_ifs <;> norm_num
    simp
  rw [if_neg hh,along]
  have hz (b : Four) (hb : b ∈ colsAt A n) :
      onGrid l u n b (missing Y X) = 0 := by
    have hd := (mem_filter.mp hb).2
    simp [onGrid,absent hn hh (show n/b.prod ∣ n from ⟨b.prod,(Nat.div_mul_cancel hd).symm⟩)]
  rw [sum_eq_zero hz,abs_zero]

theorem cost_lost (hr : MX53.Room H) (ha : admissible H A) (hs : Safe A X l u)
    (Q : Finset ℕ) (Y : ℕ) :
    (∑ q ∈ Q, |grid A l u X q (missing Y X)|) ≤ MX53.B * tax Y X Q := by
  rw [tax,mul_sum]
  apply le_trans (b:=∑ q ∈ Q, ∑ n ∈ Ico 1 X,
    (if n ∈ spoiled Y X then MX53.B * MX53.tau n^2 else 0) * |residue X q n|)
  · apply sum_le_sum
    intro q _
    rw [change_grid hs]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n hn
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (collapse hr ha hn _ _ _) (abs_nonneg _)
  rw [sum_comm]
  simp only [←mul_sum]
  simp only [ite_mul,zero_mul]
  rw [←sum_filter]
  have he : (Ico 1 X).filter (fun n => n ∈ spoiled Y X) = spoiled Y X := by
    ext n
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
  rw [he]
  simp only [mul_assoc,mul_sum,le_refl]
end MX78
