import Lane50
import Debit50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


def rest (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D U : ℕ) (n : ℕ → ℕ → ℕ) (m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  ledger H i hw X κ hq d D U n m b r j v - debitZ H i X d (radius H i d D) U r j v
variable {n : ℕ → ℕ → ℕ} {m : ℕ} {b : ℝ}
theorem regular (hp : Pair H i X (radius H i d D) U j v r) :
    rest H i hw X κ hq d D U n m b r j v =
    ∑ e ∈ tags U j v, if he : e ∈ tags U j v then
      factor H i d * (((Tile.mk hp he).track d).remainder (n j v) m +
      ((n j v:ℝ)+1)*(24*(Qs d).n*(H:ℝ)^(b-1/125))) else 0 := by
  rw [rest,ledger,dif_pos hp,debitZ,if_pos hp,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rw [dif_pos he,dif_pos he,←mode_eq (Tile.mk hp he) d]
  unfold Tile.fee factor mode
  dsimp only
  ring

theorem Joint.nonzero (a : Joint H i X R j v r) (hd : 4 ≤ (Qs d).n)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (U : ℕ) :
    MX49.paid (cover H i hw X κ hq d) R U r j v =
    (factor H i d:ℂ) * ((∑ x ∈ plane U, line H i X d j v r x) +
      ∑ x ∈ plane U, ∑ k ∈ ks H i r, ((K H i).val k:ℂ)*a.other d x k) := by
  rw [paid_exact,fiber_sum]
  have he : (factor H i d:ℂ)*(amp48 H i d:ℂ) = 1 := by
    rw [←Complex.ofReal_mul, factor, restore,Complex.ofReal_one]
  conv_lhs => rw [←one_mul (chunk ..),← he,mul_assoc]
  congr 1
  unfold line chunk
  simp only [←sum_add_distrib]
  rw [sum_comm,ks,sum_filter,mul_sum]
  apply sum_congr rfl
  intro k hk
  split
  · rename_i hc
    simp only [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm]
    exact a.decompose hw κ hq hd (mem_filter.mpr ⟨hk,hc⟩) x
  · exact mul_zero _

theorem shared (hp : ¬ Pair H i X (radius H i d D) U j v r)
    (a : Joint H i X (radius H i d D) j v r) (hd : 4 ≤ (Qs d).n) :
    rest H i hw X κ hq d D U n m b r j v = factor H i d *
      (∑ x ∈ plane U, ∑ k ∈ ks H i r, ((K H i).val k:ℂ)*a.other d x k).re := by
  rw [rest,ledger,dif_neg hp,debitZ,if_neg hp,if_pos a.div,a.nonzero hd hw κ hq U,
      Complex.re_ofReal_mul,Complex.add_re]
  ring
theorem closed (h : ¬r ∣ (j:ℤ)-v) :
    rest H i hw X κ hq d D U n m b r j v = 0 := by
  have hp : ¬ Pair H i X (radius H i d D) U j v r := fun a => h a.div
  rw [rest,ledger,dif_neg hp,debitZ,if_neg hp,if_neg h,paid_exact,fiber_sum,
    blocked _ _ _ _ _ _ _ _ _ _ h]
  simp

end MX50
